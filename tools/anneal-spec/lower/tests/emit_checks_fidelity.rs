// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! End-to-end fidelity, wide-math, negative-control, quantifier-reporting, and
//! CLI tests for `anneal-spec-lower emit-checks`.

use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
    sync::atomic::{AtomicU64, Ordering},
};

use anneal_spec_lower::{
    emit_checks::{emit_checks, EmitChecksOptions, EmittedChecks, HarnessMode},
    lower, Source,
};
use serde_json::Value;

fn emit_ok(sources: &[Source], opts: &EmitChecksOptions) -> EmittedChecks {
    emit_checks(sources, opts).unwrap_or_else(|errs| {
        panic!(
            "emit_checks failed:\n{}",
            errs.iter().map(|e| e.render(sources)).collect::<String>()
        )
    })
}

static NEXT_ID: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir()
            .join(format!("anneal-emit-checks-{tag}-{}-{id}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn rustc_bin() -> String {
    std::env::var("RUSTC").unwrap_or_else(|_| "rustc".to_string())
}

fn compile_and_run_test(dir: &Path, name: &str, src: &str, extra_args: &[&str]) -> Output {
    let rs = dir.join(format!("{name}.rs"));
    let bin = dir.join(format!("{name}_bin"));
    fs::write(&rs, src).unwrap();
    let compile = Command::new(rustc_bin())
        .arg("--edition=2021")
        .args([
            "-D",
            "warnings",
            "--check-cfg=cfg(test)",
            "--check-cfg=cfg(anneal)",
            "--check-cfg=cfg(anneal_checks)",
        ])
        .args(extra_args)
        .arg(&rs)
        .arg("-o")
        .arg(&bin)
        .output()
        .expect("invoke rustc");
    assert!(
        compile.status.success(),
        "rustc failed for `{name}`:\nstdout:\n{}\nstderr:\n{}\nsource:\n{src}",
        String::from_utf8_lossy(&compile.stdout),
        String::from_utf8_lossy(&compile.stderr),
    );
    Command::new(&bin).output().expect("run compiled test binary")
}

/// Arbitrary-precision evaluator for the lowered `Spec.lean` `fn{k}_pre` /
/// `fn{k}_post` formulas emitted by `anneal_spec_lower::lower` over all 18
/// scalar corpus functions (including `>i128` `math(...)` terms), implementing
/// `Trusted.MirSemantics` integer helpers (`intTdiv`, `intTmod`, `intEmod`,
/// `intShiftLeft`, `intShiftRight`) directly so the test pointwise-compares
/// the emitted `Spec.lean` declarations against the compiled Rust predicates.
mod lean_eval {
    use std::{cmp::Ordering, collections::BTreeMap};

    /// Exact unbounded signed integer matching Lean's `Int`.
    #[derive(Clone, Debug, Eq, PartialEq)]
    pub struct LeanInt {
        neg: bool,
        limbs: Vec<u32>,
    }

    impl LeanInt {
        fn norm(neg: bool, mut limbs: Vec<u32>) -> Self {
            while limbs.last() == Some(&0) {
                limbs.pop();
            }
            Self { neg: neg && !limbs.is_empty(), limbs }
        }

        pub fn zero() -> Self {
            Self { neg: false, limbs: Vec::new() }
        }

        pub fn from_u128(mut v: u128) -> Self {
            let mut limbs = Vec::new();
            while v != 0 {
                limbs.push(v as u32);
                v >>= 32;
            }
            Self::norm(false, limbs)
        }

        pub fn from_i128(v: i128) -> Self {
            let mut x = Self::from_u128(v.unsigned_abs());
            x.neg = v < 0 && !x.limbs.is_empty();
            x
        }

        pub fn parse_decimal(s: &str) -> Option<Self> {
            let (neg, digits) = match s.strip_prefix('-') {
                Some(rest) => (true, rest),
                None => (false, s),
            };
            if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
                return None;
            }
            let mut acc = Self::zero();
            let ten = Self::from_u128(10);
            for b in digits.bytes() {
                acc = acc.mul(&ten).add(&Self::from_u128((b - b'0') as u128));
            }
            Some(Self::norm(neg, acc.limbs))
        }

        fn is_zero(&self) -> bool {
            self.limbs.is_empty()
        }

        fn neg(&self) -> Self {
            Self { neg: !self.neg && !self.limbs.is_empty(), limbs: self.limbs.clone() }
        }

        fn cmp_mag(a: &[u32], b: &[u32]) -> Ordering {
            a.len().cmp(&b.len()).then_with(|| {
                for (x, y) in a.iter().rev().zip(b.iter().rev()) {
                    match x.cmp(y) {
                        Ordering::Equal => {}
                        ord => return ord,
                    }
                }
                Ordering::Equal
            })
        }

        fn add_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
            let n = a.len().max(b.len());
            let mut out = Vec::with_capacity(n + 1);
            let mut carry = 0u64;
            for i in 0..n {
                let sum = *a.get(i).unwrap_or(&0) as u64 + *b.get(i).unwrap_or(&0) as u64 + carry;
                out.push(sum as u32);
                carry = sum >> 32;
            }
            if carry != 0 {
                out.push(carry as u32);
            }
            out
        }

        fn sub_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
            let mut out = Vec::with_capacity(a.len());
            let mut borrow = 0i64;
            for (i, &av) in a.iter().enumerate() {
                let mut diff = av as i64 - *b.get(i).unwrap_or(&0) as i64 - borrow;
                if diff < 0 {
                    diff += 1i64 << 32;
                    borrow = 1;
                } else {
                    borrow = 0;
                }
                out.push(diff as u32);
            }
            out
        }

        fn mul_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
            if a.is_empty() || b.is_empty() {
                return Vec::new();
            }
            let mut out = vec![0u32; a.len() + b.len()];
            for (i, &av) in a.iter().enumerate() {
                let mut carry = 0u64;
                for (j, &bv) in b.iter().enumerate() {
                    let prod = av as u64 * bv as u64 + out[i + j] as u64 + carry;
                    out[i + j] = prod as u32;
                    carry = prod >> 32;
                }
                out[i + b.len()] = (out[i + b.len()] as u64 + carry) as u32;
            }
            out
        }

        fn bit_len(a: &[u32]) -> usize {
            match a.last() {
                None => 0,
                Some(&top) => (a.len() - 1) * 32 + (32 - top.leading_zeros() as usize),
            }
        }

        fn div_rem_mag(n: &[u32], d: &[u32]) -> (Vec<u32>, Vec<u32>) {
            if d.is_empty() || Self::cmp_mag(n, d) == Ordering::Less {
                return (Vec::new(), n.to_vec());
            }
            let mut q: Vec<u32> = Vec::new();
            let mut r: Vec<u32> = Vec::new();
            for bit in (0..Self::bit_len(n)).rev() {
                let mut carry = 0u32;
                for v in &mut r {
                    let next_carry = *v >> 31;
                    *v = (*v << 1) | carry;
                    carry = next_carry;
                }
                if carry != 0 {
                    r.push(carry);
                }
                if n.get(bit / 32).is_some_and(|&v| ((v >> (bit % 32)) & 1) != 0) {
                    if r.is_empty() {
                        r.push(1);
                    } else {
                        r[0] |= 1;
                    }
                }
                while r.last() == Some(&0) {
                    r.pop();
                }
                if Self::cmp_mag(&r, d) != Ordering::Less {
                    r = Self::sub_mag(&r, d);
                    while r.last() == Some(&0) {
                        r.pop();
                    }
                    let w = bit / 32;
                    if q.len() <= w {
                        q.resize(w + 1, 0);
                    }
                    q[w] |= 1u32 << (bit % 32);
                }
            }
            (q, r)
        }

        fn shl_mag(a: &[u32], s: u32) -> Vec<u32> {
            if a.is_empty() || s == 0 {
                return a.to_vec();
            }
            let ws = (s / 32) as usize;
            let bs = s % 32;
            let mut out = vec![0u32; ws + a.len() + usize::from(bs != 0)];
            let mut carry = 0u32;
            for (i, &v) in a.iter().enumerate() {
                if bs == 0 {
                    out[ws + i] = v;
                } else {
                    out[ws + i] = (v << bs) | carry;
                    carry = v >> (32 - bs);
                }
            }
            if bs != 0 && carry != 0 {
                out[ws + a.len()] = carry;
            }
            out
        }

        fn shr_mag(a: &[u32], s: u32) -> Vec<u32> {
            let ws = (s / 32) as usize;
            let bs = s % 32;
            if ws >= a.len() {
                return Vec::new();
            }
            let len = a.len() - ws;
            let mut out = vec![0u32; len];
            for (i, slot) in out.iter_mut().enumerate() {
                let lo = a[ws + i];
                *slot = if bs == 0 {
                    lo
                } else {
                    let hi = *a.get(ws + i + 1).unwrap_or(&0);
                    (lo >> bs) | (hi << (32 - bs))
                };
            }
            out
        }

        fn add(&self, rhs: &Self) -> Self {
            if self.neg == rhs.neg {
                Self::norm(self.neg, Self::add_mag(&self.limbs, &rhs.limbs))
            } else {
                match Self::cmp_mag(&self.limbs, &rhs.limbs) {
                    Ordering::Equal => Self::zero(),
                    Ordering::Greater => {
                        Self::norm(self.neg, Self::sub_mag(&self.limbs, &rhs.limbs))
                    }
                    Ordering::Less => Self::norm(rhs.neg, Self::sub_mag(&rhs.limbs, &self.limbs)),
                }
            }
        }

        fn sub(&self, rhs: &Self) -> Self {
            self.add(&rhs.neg())
        }

        fn mul(&self, rhs: &Self) -> Self {
            Self::norm(self.neg ^ rhs.neg, Self::mul_mag(&self.limbs, &rhs.limbs))
        }

        fn tdiv(&self, rhs: &Self) -> Self {
            if rhs.is_zero() {
                return Self::zero();
            }
            let (q, _) = Self::div_rem_mag(&self.limbs, &rhs.limbs);
            Self::norm(self.neg ^ rhs.neg, q)
        }

        fn tmod(&self, rhs: &Self) -> Self {
            if rhs.is_zero() {
                return self.clone();
            }
            let (_, r) = Self::div_rem_mag(&self.limbs, &rhs.limbs);
            Self::norm(self.neg, r)
        }

        fn emod(&self, rhs: &Self) -> Self {
            if rhs.is_zero() {
                return self.clone();
            }
            let (_, r) = Self::div_rem_mag(&self.limbs, &rhs.limbs);
            let rem = Self::norm(false, r);
            if !self.neg || rem.is_zero() {
                rem
            } else {
                Self::norm(false, Self::sub_mag(&rhs.limbs, &rem.limbs))
            }
        }

        fn shl(&self, s: u32) -> Self {
            Self::norm(self.neg, Self::shl_mag(&self.limbs, s))
        }

        fn shr(&self, s: u32) -> Self {
            if s == 0 || self.is_zero() {
                return self.clone();
            }
            if !self.neg {
                Self::norm(false, Self::shr_mag(&self.limbs, s))
            } else {
                let n = Self::sub_mag(&self.limbs, &[1]);
                let shifted = Self::shr_mag(&n, s);
                Self::norm(true, Self::add_mag(&shifted, &[1]))
            }
        }

        fn to_u32(&self) -> u32 {
            assert!(!self.neg && self.limbs.len() <= 1, "shift amount out of u32 range: {self:?}");
            *self.limbs.first().unwrap_or(&0)
        }
    }

    impl Ord for LeanInt {
        fn cmp(&self, other: &Self) -> Ordering {
            match (self.neg, other.neg) {
                (true, false) => Ordering::Less,
                (false, true) => Ordering::Greater,
                (false, false) => Self::cmp_mag(&self.limbs, &other.limbs),
                (true, true) => Self::cmp_mag(&other.limbs, &self.limbs),
            }
        }
    }

    impl PartialOrd for LeanInt {
        fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
            Some(self.cmp(other))
        }
    }

    #[derive(Clone, Debug, PartialEq, Eq)]
    pub enum Val {
        Int(LeanInt),
        Bool(bool),
    }

    impl Val {
        pub fn i(v: i128) -> Self {
            Val::Int(LeanInt::from_i128(v))
        }
        pub fn u(v: u128) -> Self {
            Val::Int(LeanInt::from_u128(v))
        }
        pub fn parse(s: &str) -> Self {
            match s {
                "true" => Val::Bool(true),
                "false" => Val::Bool(false),
                _ => Val::Int(
                    LeanInt::parse_decimal(s)
                        .unwrap_or_else(|| panic!("invalid Val literal `{s}`")),
                ),
            }
        }
        fn as_int(&self) -> &LeanInt {
            match self {
                Val::Int(n) => n,
                Val::Bool(b) => panic!("expected Int, got Bool({b})"),
            }
        }
        fn as_bool(&self) -> bool {
            match self {
                Val::Bool(b) => *b,
                Val::Int(n) => panic!("expected Bool, got Int({n:?})"),
            }
        }
    }

    pub fn try_extract_decl_body(spec_lean: &str, decl_name: &str) -> Option<String> {
        let needle = format!("noncomputable def {decl_name} ");
        let start = spec_lean.find(&needle)?;
        let rest = &spec_lean[start..];
        let assign = rest.find(":=\n").expect("decl body `:=\\n`");
        let body_start = &rest[assign + 3..];
        let end = body_start.find("\n\n").unwrap_or(body_start.len());
        Some(body_start[..end].trim().to_string())
    }

    pub fn extract_decl_body(spec_lean: &str, decl_name: &str) -> String {
        try_extract_decl_body(spec_lean, decl_name)
            .unwrap_or_else(|| panic!("missing `{decl_name}` in Spec.lean"))
    }

    pub fn find_fn_index(spec_lean: &str, target: &str) -> usize {
        let needle = format!("\"rust-path-v1::{target}\"");
        let pos =
            spec_lean.find(&needle).unwrap_or_else(|| panic!("missing `{target}` id in Spec.lean"));
        let before = &spec_lean[..pos];
        let def_pos = before.rfind("def fn").expect("def fn{k}_id");
        let after_fn = &before[def_pos + 6..];
        let under = after_fn.find("_id").expect("_id");
        after_fn[..under].parse().expect("fn index")
    }

    fn tokenize(s: &str) -> Vec<String> {
        let mut out = Vec::new();
        let chars: Vec<char> = s.chars().collect();
        let mut i = 0;
        while i < chars.len() {
            let c = chars[i];
            if c.is_whitespace() {
                i += 1;
                continue;
            }
            if c == '=' && chars.get(i + 1) == Some(&'>') {
                out.push("=>".to_string());
                i += 2;
                continue;
            }
            if matches!(
                c,
                '(' | ')'
                    | ';'
                    | '+'
                    | '-'
                    | '*'
                    | '='
                    | '<'
                    | '>'
                    | '≠'
                    | '≤'
                    | '≥'
                    | '∧'
                    | '∨'
                    | '¬'
                    | '→'
                    | '↔'
            ) {
                out.push(c.to_string());
                i += 1;
                continue;
            }
            if c == ':' {
                if chars.get(i + 1) == Some(&'=') {
                    out.push(":=".to_string());
                    i += 2;
                } else {
                    out.push(":".to_string());
                    i += 1;
                }
                continue;
            }
            let start = i;
            while i < chars.len()
                && !chars[i].is_whitespace()
                && !matches!(
                    chars[i],
                    '(' | ')'
                        | ';'
                        | ':'
                        | '+'
                        | '-'
                        | '*'
                        | '='
                        | '<'
                        | '>'
                        | '≠'
                        | '≤'
                        | '≥'
                        | '∧'
                        | '∨'
                        | '¬'
                        | '→'
                        | '↔'
                )
            {
                i += 1;
            }
            out.push(chars[start..i].iter().collect());
        }
        out
    }

    struct Parser<'a> {
        toks: Vec<String>,
        pos: usize,
        args: &'a [Val],
        ret: Option<&'a Val>,
        locals: BTreeMap<String, Val>,
    }

    impl<'a> Parser<'a> {
        fn peek(&self) -> Option<&str> {
            self.toks.get(self.pos).map(String::as_str)
        }

        fn next(&mut self) -> String {
            let t = self.toks[self.pos].clone();
            self.pos += 1;
            t
        }

        fn expect(&mut self, tok: &str) {
            let got = self.next();
            assert_eq!(got, tok, "expected `{tok}`, got `{got}` at pos {}", self.pos);
        }

        fn eval_expr(&mut self) -> Val {
            self.eval_iff()
        }

        fn eval_iff(&mut self) -> Val {
            let mut v = self.eval_and();
            while self.peek() == Some("↔") {
                self.next();
                let r = self.eval_and();
                v = Val::Bool(v.as_bool() == r.as_bool());
            }
            v
        }

        fn eval_and(&mut self) -> Val {
            let mut v = self.eval_cmp();
            while self.peek() == Some("∧") {
                self.next();
                let r = self.eval_cmp();
                v = Val::Bool(v.as_bool() && r.as_bool());
            }
            v
        }

        fn eval_cmp(&mut self) -> Val {
            let v = self.eval_add();
            match self.peek() {
                Some("=") => {
                    self.next();
                    let r = self.eval_add();
                    Val::Bool(v == r)
                }
                Some("≠") => {
                    self.next();
                    let r = self.eval_add();
                    Val::Bool(v != r)
                }
                Some("<") => {
                    self.next();
                    let r = self.eval_add();
                    Val::Bool(v.as_int() < r.as_int())
                }
                Some("≤") => {
                    self.next();
                    let r = self.eval_add();
                    Val::Bool(v.as_int() <= r.as_int())
                }
                Some(">") => {
                    self.next();
                    let r = self.eval_add();
                    Val::Bool(v.as_int() > r.as_int())
                }
                Some("≥") => {
                    self.next();
                    let r = self.eval_add();
                    Val::Bool(v.as_int() >= r.as_int())
                }
                _ => v,
            }
        }

        fn eval_add(&mut self) -> Val {
            let mut v = self.eval_atom_or_app();
            loop {
                match self.peek() {
                    Some("+") => {
                        self.next();
                        let r = self.eval_atom_or_app();
                        v = Val::Int(v.as_int().add(r.as_int()));
                    }
                    Some("-") => {
                        self.next();
                        let r = self.eval_atom_or_app();
                        v = Val::Int(v.as_int().sub(r.as_int()));
                    }
                    _ => break,
                }
            }
            v
        }

        fn eval_atom_or_app(&mut self) -> Val {
            match self.peek() {
                Some("-") => {
                    self.next();
                    let a = self.eval_atom();
                    Val::Int(a.as_int().neg())
                }
                Some("let") => {
                    self.next();
                    let name = self.next();
                    self.expect(":");
                    let _ty = self.next();
                    self.expect(":=");
                    let val = self.eval_expr();
                    self.expect(";");
                    let prev = self.locals.insert(name.clone(), val);
                    let res = self.eval_expr();
                    match prev {
                        Some(p) => {
                            self.locals.insert(name, p);
                        }
                        None => {
                            self.locals.remove(&name);
                        }
                    }
                    res
                }
                Some("if") => {
                    self.next();
                    let c = self.eval_expr().as_bool();
                    self.expect("then");
                    let t = self.eval_expr();
                    self.expect("else");
                    let f = self.eval_expr();
                    if c {
                        t
                    } else {
                        f
                    }
                }
                Some("fun") => {
                    self.next();
                    self.expect("(");
                    let mut binders = Vec::new();
                    while self.peek() != Some(":") {
                        binders.push(self.next());
                    }
                    self.expect(":");
                    let _ty = self.next();
                    self.expect(")");
                    self.expect("=>");
                    let body_start = self.pos;
                    let mut depth = 0usize;
                    while let Some(tok) = self.peek() {
                        if tok == "(" {
                            depth += 1;
                        } else if tok == ")" {
                            if depth == 0 {
                                break;
                            }
                            depth -= 1;
                        }
                        self.pos += 1;
                    }
                    let body_toks = self.toks[body_start..self.pos].to_vec();
                    self.expect(")");
                    let mut arg_vals = Vec::with_capacity(binders.len());
                    for _ in 0..binders.len() {
                        arg_vals.push(self.eval_atom());
                    }
                    let mut sub = Parser {
                        toks: body_toks,
                        pos: 0,
                        args: self.args,
                        ret: self.ret,
                        locals: self.locals.clone(),
                    };
                    for (b, v) in binders.into_iter().zip(arg_vals) {
                        sub.locals.insert(b, v);
                    }
                    sub.eval_expr()
                }
                Some("Trusted.MirSemantics.intTdiv") => {
                    self.next();
                    let a = self.eval_atom();
                    let b = self.eval_atom();
                    Val::Int(a.as_int().tdiv(b.as_int()))
                }
                Some("Trusted.MirSemantics.intTmod") => {
                    self.next();
                    let a = self.eval_atom();
                    let b = self.eval_atom();
                    Val::Int(a.as_int().tmod(b.as_int()))
                }
                Some("Trusted.MirSemantics.intEmod") => {
                    self.next();
                    let a = self.eval_atom();
                    let b = self.eval_atom();
                    Val::Int(a.as_int().emod(b.as_int()))
                }
                Some("Trusted.MirSemantics.intShiftLeft") => {
                    self.next();
                    let a = self.eval_atom();
                    let s = self.eval_atom().as_int().to_u32();
                    Val::Int(a.as_int().shl(s))
                }
                Some("Trusted.MirSemantics.intShiftRight") => {
                    self.next();
                    let a = self.eval_atom();
                    let s = self.eval_atom().as_int().to_u32();
                    Val::Int(a.as_int().shr(s))
                }
                Some("Int.neg") => {
                    self.next();
                    let a = self.eval_atom();
                    Val::Int(a.as_int().neg())
                }
                Some("Int.toNat") => {
                    self.next();
                    let a = self.eval_atom();
                    let zero = LeanInt::zero();
                    let v = a.as_int();
                    Val::Int(if v < &zero { zero } else { v.clone() })
                }
                Some("specInt") | Some("specBool") => {
                    self.next();
                    self.eval_atom()
                }
                Some("specArg") => {
                    self.next();
                    self.expect("_q__anneal");
                    let idx: usize = self.next().parse().expect("arg idx");
                    self.args[idx].clone()
                }
                _ => self.eval_atom(),
            }
        }

        fn eval_atom(&mut self) -> Val {
            match self.peek() {
                Some("(") => {
                    self.next();
                    if self.peek() == Some("fun") {
                        return self.eval_atom_or_app();
                    }
                    let v = self.eval_expr();
                    if self.peek() == Some(":") {
                        self.next();
                        let _ty = self.next();
                    }
                    self.expect(")");
                    v
                }
                Some("true") | Some("True") => {
                    self.next();
                    Val::Bool(true)
                }
                Some("false") | Some("False") => {
                    self.next();
                    Val::Bool(false)
                }
                Some("_ret__anneal") => {
                    self.next();
                    self.ret.expect("ret bound").clone()
                }
                Some(tok) => {
                    let s = tok.to_string();
                    self.next();
                    if let Some(v) = self.locals.get(&s) {
                        return v.clone();
                    }
                    Val::Int(
                        LeanInt::parse_decimal(&s)
                            .unwrap_or_else(|| panic!("unexpected token `{s}`")),
                    )
                }
                None => panic!("unexpected EOF in Lean expression"),
            }
        }
    }

    pub fn eval_prop(body: &str, args: &[Val], ret: Option<&Val>) -> bool {
        let mut p = Parser { toks: tokenize(body), pos: 0, args, ret, locals: BTreeMap::new() };
        let res = p.eval_expr().as_bool();
        assert_eq!(p.pos, p.toks.len(), "trailing tokens in `{body}`");
        res
    }
}

/// 18-function Profile v1 scalar differential fidelity corpus covering
/// wrapping/checked overflow, truncating div/rem, Euclidean div/rem,
/// saturating ops, shifts, and >i128 wide `math(...)` arithmetic.
const FIDELITY_CORPUS: &str = r#"
#[cfg_attr(anneal, anneal::spec(ensures(|ret| ret == (math(a) + math(b)) as i8)))]
pub fn add_wrap_cast(a: i8, b: i8) -> i8 { a.wrapping_add(b) }

#[cfg_attr(anneal, anneal::spec(requires(no_overflow_add(a, b)), ensures(|ret| math(ret) == math(a) + math(b))))]
pub fn add_no_ovf(a: i8, b: i8) -> i8 { a + b }

#[cfg_attr(anneal, anneal::spec(ensures(|ret| ret == a.wrapping_sub(b))))]
pub fn sub_wrap(a: u8, b: u8) -> u8 { a.wrapping_sub(b) }

#[cfg_attr(anneal, anneal::spec(requires(d != 0 && no_overflow_div(a, d)), ensures(|ret| math(ret) == math(a / d))))]
pub fn tdiv_checked(a: i8, d: i8) -> i8 { a / d }

#[cfg_attr(anneal, anneal::spec(requires(d != 0), ensures(|ret| math(ret) == math(a % d))))]
pub fn trem_math(a: i8, d: i8) -> i8 { a.wrapping_rem(d) }

#[cfg_attr(anneal, anneal::spec(requires(d != 0), ensures(|ret| ret == a.wrapping_div_euclid(d))))]
pub fn ediv_wrap(a: i8, d: i8) -> i8 { a.wrapping_div_euclid(d) }

#[cfg_attr(anneal, anneal::spec(requires(d != 0), ensures(|ret| ret == a.wrapping_rem_euclid(d))))]
pub fn erem_wrap(a: i8, d: i8) -> i8 { a.wrapping_rem_euclid(d) }

#[cfg_attr(anneal, anneal::spec(ensures(|ret| ret == (a << 7))))]
pub fn shl_const(a: i8) -> i8 { a << 7 }

#[cfg_attr(anneal, anneal::spec(ensures(|ret| ret == (a >> 2))))]
pub fn ashr_const(a: i8) -> i8 { a >> 2 }

#[cfg_attr(anneal, anneal::spec(ensures(|ret| ret == (a >> 2))))]
pub fn lshr_const(a: u8) -> u8 { a >> 2 }

#[cfg_attr(anneal, anneal::spec(ensures(|ret| ret == a.wrapping_shl(n))))]
pub fn wshl(a: u8, n: u32) -> u8 { a.wrapping_shl(n) }

#[cfg_attr(anneal, anneal::spec(ensures(|ret| ret == a.wrapping_shr(n))))]
pub fn wshr(a: i8, n: u32) -> i8 { a.wrapping_shr(n) }

#[cfg_attr(anneal, anneal::spec(ensures(|ret| ret == a.saturating_add(b))))]
pub fn sat_add(a: i8, b: i8) -> i8 { a.saturating_add(b) }

#[cfg_attr(anneal, anneal::spec(ensures(|ret| ret == a.saturating_neg())))]
pub fn sat_neg(a: i8) -> i8 { a.saturating_neg() }

#[cfg_attr(anneal, anneal::spec(requires(d != 0), ensures(|ret| ret == a.wrapping_div(d))))]
pub fn wdiv(a: i8, d: i8) -> i8 { a.wrapping_div(d) }

#[cfg_attr(anneal, anneal::spec(requires(d != 0), ensures(|ret| ret == a.div_euclid(d))))]
pub fn ediv_u8(a: u8, d: u8) -> u8 { a.div_euclid(d) }

#[cfg_attr(anneal, anneal::spec(ensures(|ret| ret == (math(a) + math(b) > math(u128::MAX)))))]
pub fn wide_u128_overflow_detect(a: u128, b: u128) -> bool { a.checked_add(b).is_none() }

#[cfg_attr(anneal, anneal::spec(requires(d != 0 && no_overflow_div(a, d)), ensures(|ret| math(ret) == math(a / d))))]
pub fn wide_i128_div_checked(a: i128, d: i128) -> i128 { a / d }
"#;

#[test]
fn profile_v1_differential_fidelity_corpus_18_functions() {
    let sources = vec![Source {
        label: "corpus.rs".to_string(),
        text: FIDELITY_CORPUS.to_string(),
        module: Vec::new(),
    }];

    // 1. Verify Lean lowering succeeds on the exact same 18-function corpus
    //    and uses Lean's canonical unbounded operator helpers.
    let lowered = lower(&sources).unwrap_or_else(|errs| {
        panic!(
            "Lean lowering failed:\n{}",
            errs.iter().map(|e| e.render(&sources)).collect::<String>()
        )
    });
    for needle in [
        "Trusted.MirSemantics.intTdiv",
        "Trusted.MirSemantics.intTmod",
        "Trusted.MirSemantics.intEmod",
        "Trusted.MirSemantics.intShiftLeft",
        "Trusted.MirSemantics.intShiftRight",
    ] {
        assert!(lowered.spec_lean.contains(needle), "expected `{needle}` in lowered Spec.lean");
    }

    // 2. Emit runtime wrappers and deterministic property-test harness.
    let opts = EmitChecksOptions { cases: 64, ..EmitChecksOptions::default() };
    let emitted = emit_checks(&sources, &opts).unwrap_or_else(|errs| {
        panic!(
            "emit_checks failed:\n{}",
            errs.iter().map(|e| e.render(&sources)).collect::<String>()
        )
    });
    let report: Value = serde_json::from_str(&emitted.report_json).unwrap();
    assert_eq!(report["functions"].as_array().unwrap().len(), 18);
    // Every non-`may_diverge` contract inherits default termination, which is
    // reported uniformly as an unchecked `terminates` caveat (0 quantifiers,
    // 0 `max_steps`).
    assert_eq!(emitted.unchecked_clauses.len(), 18);
    assert!(emitted.unchecked_clauses.iter().all(|u| u.clause_kind == "terminates"));

    // 3. Compile and execute the emitted self-contained property-test harness
    //    with `rustc --test`.
    let tmp = TempDir::new("fidelity-corpus");
    let test_crate = format!("{FIDELITY_CORPUS}\n{}\n", emitted.tests_rs);
    let out = compile_and_run_test(tmp.path(), "corpus_tests", &test_crate, &["--test"]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "property-test harness failed:\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    assert!(
        stdout.contains("18 passed; 0 failed"),
        "expected all 18 corpus property tests to pass, got:\n{stdout}"
    );

    // 4. Compile and execute the `#[cfg(anneal_checks)]` runtime wrappers and
    //    emit pointwise `(pre, post)` results across ALL 18 functions (both
    //    satisfying and violating cases, including `>i128` `math(...)`) to
    //    differentially compare directly against the lowered `Spec.lean`
    //    `fn{k}_pre` and `fn{k}_post` formulas.
    let wrapper_driver = format!(
        r#"{FIDELITY_CORPUS}
{wrappers}

fn main() {{
    use anneal_checks_wrappers::*;
    macro_rules! diff2 {{
        ($name:literal, $pre:ident, $post:ident, $a:expr, $b:expr, $ret:expr) => {{
            println!("DIFF|{{}}|{{}},{{}}|{{}}|{{}}|{{}}", $name, $a, $b, $ret, $pre($a, $b), $post($a, $b, $ret));
        }};
    }}
    macro_rules! diff1 {{
        ($name:literal, $pre:ident, $post:ident, $a:expr, $ret:expr) => {{
            println!("DIFF|{{}}|{{}}|{{}}|{{}}|{{}}", $name, $a, $ret, $pre($a), $post($a, $ret));
        }};
    }}

    // Pointwise differential table covering all 18 functions (valid + invalid).
    diff2!("add_wrap_cast", pre_add_wrap_cast, post_add_wrap_cast, 120i8, 20i8, -116i8);
    diff2!("add_wrap_cast", pre_add_wrap_cast, post_add_wrap_cast, 120i8, 20i8, 0i8);
    diff2!("add_no_ovf", pre_add_no_ovf, post_add_no_ovf, 100i8, 27i8, 127i8);
    diff2!("add_no_ovf", pre_add_no_ovf, post_add_no_ovf, 100i8, 28i8, -128i8);
    diff2!("sub_wrap", pre_sub_wrap, post_sub_wrap, 5u8, 10u8, 251u8);
    diff2!("sub_wrap", pre_sub_wrap, post_sub_wrap, 5u8, 10u8, 0u8);
    diff2!("tdiv_checked", pre_tdiv_checked, post_tdiv_checked, -7i8, 3i8, -2i8);
    diff2!("tdiv_checked", pre_tdiv_checked, post_tdiv_checked, -128i8, -1i8, -128i8);
    diff2!("tdiv_checked", pre_tdiv_checked, post_tdiv_checked, -7i8, 0i8, 0i8);
    diff2!("trem_math", pre_trem_math, post_trem_math, -7i8, 3i8, -1i8);
    diff2!("trem_math", pre_trem_math, post_trem_math, -7i8, 3i8, 2i8);
    diff2!("trem_math", pre_trem_math, post_trem_math, 7i8, -3i8, 1i8);
    diff2!("trem_math", pre_trem_math, post_trem_math, -7i8, -3i8, -1i8);
    diff2!("ediv_wrap", pre_ediv_wrap, post_ediv_wrap, -7i8, 3i8, -3i8);
    diff2!("ediv_wrap", pre_ediv_wrap, post_ediv_wrap, -7i8, 3i8, -2i8);
    diff2!("erem_wrap", pre_erem_wrap, post_erem_wrap, -7i8, 3i8, 2i8);
    diff2!("erem_wrap", pre_erem_wrap, post_erem_wrap, -7i8, 3i8, -1i8);
    diff1!("shl_const", pre_shl_const, post_shl_const, 1i8, -128i8);
    diff1!("shl_const", pre_shl_const, post_shl_const, -1i8, -128i8);
    diff1!("shl_const", pre_shl_const, post_shl_const, 1i8, 0i8);
    diff1!("ashr_const", pre_ashr_const, post_ashr_const, -8i8, -2i8);
    diff1!("ashr_const", pre_ashr_const, post_ashr_const, -8i8, 2i8);
    diff1!("lshr_const", pre_lshr_const, post_lshr_const, 255u8, 63u8);
    diff1!("lshr_const", pre_lshr_const, post_lshr_const, 255u8, 64u8);
    diff2!("wshl", pre_wshl, post_wshl, 1u8, 8u32, 1u8);
    diff2!("wshl", pre_wshl, post_wshl, 1u8, 8u32, 0u8);
    diff2!("wshr", pre_wshr, post_wshr, -8i8, 10u32, -2i8);
    diff2!("wshr", pre_wshr, post_wshr, -8i8, 10u32, 0i8);
    diff2!("sat_add", pre_sat_add, post_sat_add, 100i8, 50i8, 127i8);
    diff2!("sat_add", pre_sat_add, post_sat_add, 100i8, 50i8, -106i8);
    diff1!("sat_neg", pre_sat_neg, post_sat_neg, -128i8, 127i8);
    diff1!("sat_neg", pre_sat_neg, post_sat_neg, -128i8, -128i8);
    diff2!("wdiv", pre_wdiv, post_wdiv, -128i8, -1i8, -128i8);
    diff2!("wdiv", pre_wdiv, post_wdiv, -128i8, -1i8, 127i8);
    diff2!("ediv_u8", pre_ediv_u8, post_ediv_u8, 255u8, 10u8, 25u8);
    diff2!("ediv_u8", pre_ediv_u8, post_ediv_u8, 255u8, 10u8, 26u8);
    diff2!("wide_u128_overflow_detect", pre_wide_u128_overflow_detect, post_wide_u128_overflow_detect, u128::MAX, 1u128, true);
    diff2!("wide_u128_overflow_detect", pre_wide_u128_overflow_detect, post_wide_u128_overflow_detect, u128::MAX, 1u128, false);
    diff2!("wide_u128_overflow_detect", pre_wide_u128_overflow_detect, post_wide_u128_overflow_detect, u128::MAX, 0u128, false);
    diff2!("wide_i128_div_checked", pre_wide_i128_div_checked, post_wide_i128_div_checked, i128::MIN, 2i128, i128::MIN / 2);
    diff2!("wide_i128_div_checked", pre_wide_i128_div_checked, post_wide_i128_div_checked, i128::MIN, -1i128, i128::MIN);
    diff2!("wide_i128_div_checked", pre_wide_i128_div_checked, post_wide_i128_div_checked, i128::MIN, 0i128, 0i128);

    // Exercise checked wrappers end-to-end.
    assert_eq!(checked_add_wrap_cast(120, 20), -116);
    assert_eq!(checked_add_no_ovf(100, 27), 127);
    assert_eq!(checked_sub_wrap(5, 10), 251);
    assert_eq!(checked_tdiv_checked(-7, 3), -2);
    assert_eq!(checked_trem_math(-7, 3), -1);
    assert_eq!(checked_ediv_wrap(-7, 3), -3);
    assert_eq!(checked_erem_wrap(-7, 3), 2);
    assert_eq!(checked_shl_const(1), -128);
    assert_eq!(checked_ashr_const(-8), -2);
    assert_eq!(checked_lshr_const(255), 63);
    assert_eq!(checked_wshl(1, 8), 1);
    assert_eq!(checked_wshr(-8, 10), -2);
    assert_eq!(checked_sat_add(100, 50), 127);
    assert_eq!(checked_sat_neg(-128), 127);
    assert_eq!(checked_wdiv(-128, -1), -128);
    assert_eq!(checked_ediv_u8(255, 10), 25);
    assert!(checked_wide_u128_overflow_detect(u128::MAX, 1));
    assert!(!checked_wide_u128_overflow_detect(u128::MAX, 0));
    assert_eq!(checked_wide_i128_div_checked(i128::MIN, 2), i128::MIN / 2);

    // Wrapper must panic when precondition is violated.
    let pre_fail = std::panic::catch_unwind(|| checked_add_no_ovf(100, 28));
    assert!(pre_fail.is_err(), "expected wrapper to panic on violated precondition");
}}
"#,
        wrappers = emitted.wrappers_rs
    );
    let wout = compile_and_run_test(
        tmp.path(),
        "corpus_wrappers",
        &wrapper_driver,
        &["--cfg", "anneal_checks"],
    );
    assert!(
        wout.status.success(),
        "wrapper driver failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&wout.stdout),
        String::from_utf8_lossy(&wout.stderr),
    );

    // 5. Pointwise compare EVERY compiled Rust `(pre, post)` output directly
    //    against the arbitrary-precision Lean evaluation of `Spec.lean`
    //    `fn{k}_pre` and `fn{k}_post` across all 18 functions.
    {
        use std::collections::BTreeSet;

        use lean_eval::{eval_prop, extract_decl_body, find_fn_index, try_extract_decl_body, Val};
        let wstdout = String::from_utf8_lossy(&wout.stdout);
        let mut seen_fns = BTreeSet::new();
        let mut seen_pre = [false, false];
        let mut seen_post = [false, false];
        let mut checked_rows = 0usize;
        for line in wstdout.lines() {
            let Some(rest) = line.strip_prefix("DIFF|") else { continue };
            let parts: Vec<&str> = rest.split('|').collect();
            assert_eq!(parts.len(), 5, "malformed DIFF line: `{line}`");
            let name = parts[0];
            let args: Vec<Val> = parts[1].split(',').map(Val::parse).collect();
            let ret = Val::parse(parts[2]);
            let rust_pre: bool = parts[3].parse().unwrap();
            let rust_post: bool = parts[4].parse().unwrap();

            let k = find_fn_index(&lowered.spec_lean, name);
            let lean_pre = match try_extract_decl_body(&lowered.spec_lean, &format!("fn{k}_pre")) {
                Some(pre_body) => eval_prop(&pre_body, &args, None),
                None => {
                    let contract_needle = format!("noncomputable def fn{k}_contract ");
                    let c_start = lowered
                        .spec_lean
                        .find(&contract_needle)
                        .unwrap_or_else(|| panic!("missing `{contract_needle}`"));
                    let c_rest = &lowered.spec_lean[c_start..];
                    let c_end = c_rest.find("\n\n").unwrap_or(c_rest.len());
                    assert!(
                        !c_rest[..c_end].contains("behaviorPre :=")
                            && !c_rest[..c_end].contains("safetyPre :="),
                        "expected default unconditional pre in fn{k}_contract"
                    );
                    true
                }
            };
            let post_body = extract_decl_body(&lowered.spec_lean, &format!("fn{k}_post"));
            let lean_post = eval_prop(&post_body, &args, Some(&ret));

            assert_eq!(
                lean_pre, rust_pre,
                "Spec.lean fn{k}_pre vs Rust pre_{name} mismatch on args={args:?}"
            );
            assert_eq!(
                lean_post, rust_post,
                "Spec.lean fn{k}_post vs Rust post_{name} mismatch on args={args:?}, ret={ret:?}"
            );
            seen_fns.insert(name.to_string());
            seen_pre[usize::from(rust_pre)] = true;
            seen_post[usize::from(rust_post)] = true;
            checked_rows += 1;
        }
        assert_eq!(
            seen_fns.len(),
            18,
            "expected pointwise Lean-vs-Rust differential check across all 18 functions, got {}",
            seen_fns.len()
        );
        assert!(seen_pre == [true, true] && seen_post == [true, true]);
        assert!(checked_rows >= 40);

        // Negative control on lowered Spec.lean: mutating `intTmod` to
        // `intEmod` causes pointwise disagreement with compiled Rust
        // `post_trem_math(-7, 3, -1)` (where Rust returned `true`).
        let k_rem = find_fn_index(&lowered.spec_lean, "trem_math");
        let rem_post = extract_decl_body(&lowered.spec_lean, &format!("fn{k_rem}_post"));
        let bad_rem_post =
            rem_post.replace("Trusted.MirSemantics.intTmod", "Trusted.MirSemantics.intEmod");
        assert_ne!(bad_rem_post, rem_post);
        let args = [Val::i(-7), Val::i(3)];
        let ret = Val::i(-1);
        assert!(eval_prop(&rem_post, &args, Some(&ret)));
        assert!(
            !eval_prop(&bad_rem_post, &args, Some(&ret)),
            "mutated Spec.lean Euclidean remainder must disagree with compiled Rust post_trem_math"
        );
        // Also confirm arbitrary-precision Lean evaluation of `u128::MAX + 1`
        // and `i128::MIN / -1` directly.
        let k_u128 = find_fn_index(&lowered.spec_lean, "wide_u128_overflow_detect");
        let u128_post = extract_decl_body(&lowered.spec_lean, &format!("fn{k_u128}_post"));
        assert!(eval_prop(&u128_post, &[Val::u(u128::MAX), Val::u(1)], Some(&Val::Bool(true))));
    }
}

#[test]
fn wide_math_div_overflow_catches_wrapping_div_without_panicking() {
    // Both `i8::MIN / -1` (+128 vs -128) and `i128::MIN / -1` (+2^127 vs
    // i128::MIN) overflow native division; wide `math(...)` evaluation must
    // compute the exact unbounded Lean `intTdiv` result and report a clean
    // postcondition failure rather than panicking or wrapping.
    let src = r#"
#[cfg_attr(anneal, anneal::spec(requires(d != 0), ensures(|ret| math(ret) == math(a / d))))]
pub fn tdiv_i8_buggy(a: i8, d: i8) -> i8 { a.wrapping_div(d) }

#[cfg_attr(anneal, anneal::spec(requires(d != 0), ensures(|ret| math(ret) == math(a / d))))]
pub fn tdiv_i128_buggy(a: i128, d: i128) -> i128 { a.wrapping_div(d) }
"#;
    let sources = vec![Source { label: "wide.rs".into(), text: src.into(), module: Vec::new() }];
    let emitted = emit_ok(&sources, &EmitChecksOptions { cases: 16, ..Default::default() });

    let tmp = TempDir::new("wide-math-div");

    // 1. Direct check on the emitted predicates: must return `false` without
    //    panicking on both `(-128i8, -1i8)` and `(i128::MIN, -1i128)`.
    let pred_driver = format!(
        r#"{src}
{wrappers}

fn main() {{
    use anneal_checks_wrappers::*;
    assert!(pre_tdiv_i8_buggy(-128, -1));
    assert!(!post_tdiv_i8_buggy(-128, -1, -128));
    assert!(post_tdiv_i8_buggy(-7, 3, -2));

    assert!(pre_tdiv_i128_buggy(i128::MIN, -1));
    assert!(!post_tdiv_i128_buggy(i128::MIN, -1, i128::MIN));
    assert!(post_tdiv_i128_buggy(i128::MIN, 2, i128::MIN / 2));
}}
"#,
        wrappers = emitted.wrappers_rs
    );
    let pred_out =
        compile_and_run_test(tmp.path(), "wide_pred", &pred_driver, &["--cfg", "anneal_checks"]);
    assert!(
        pred_out.status.success(),
        "wide-math predicate check failed:\n{}",
        String::from_utf8_lossy(&pred_out.stderr)
    );

    // 2. Running the generated property tests MUST fail cleanly on both
    //    functions (catching `-128 != 128` and `i128::MIN != 2^127`).
    let test_crate = format!("{src}\n{}\n", emitted.tests_rs);
    let test_out = compile_and_run_test(tmp.path(), "wide_tests", &test_crate, &["--test"]);
    let stdout = String::from_utf8_lossy(&test_out.stdout);
    assert!(
        !test_out.status.success(),
        "expected buggy wrapping_div to fail property tests, but passed:\n{stdout}"
    );
    assert!(
        stdout.contains("0 passed; 2 failed") && stdout.contains("postcondition failed"),
        "expected both wide-math tests to fail with postcondition failure, got:\n{stdout}"
    );
}

#[test]
fn negative_control_mislowered_remainder_fails_differential_check() {
    let src = r#"
#[cfg_attr(anneal, anneal::spec(requires(d != 0), ensures(|ret| math(ret) == math(a % d))))]
pub fn trem_math(a: i8, d: i8) -> i8 { a.wrapping_rem(d) }
"#;
    let sources = vec![Source { label: "rem.rs".into(), text: src.into(), module: Vec::new() }];
    let emitted = emit_ok(&sources, &EmitChecksOptions { cases: 32, ..Default::default() });

    let tmp = TempDir::new("neg-control-rem");

    // Control baseline: unmodified truncating remainder (`tmod`) MUST pass.
    let good_crate = format!("{src}\n{}\n", emitted.tests_rs);
    let good_out = compile_and_run_test(tmp.path(), "rem_good", &good_crate, &["--test"]);
    assert!(
        good_out.status.success(),
        "baseline trem_math should pass:\n{}",
        String::from_utf8_lossy(&good_out.stdout)
    );

    // Negative control: deliberately mis-lower `%` as Euclidean remainder
    // (`emod`) instead of truncating remainder (`tmod`) in `post_trem_math`.
    let post_pos = emitted
        .tests_rs
        .find("pub fn post_trem_math")
        .expect("expected `pub fn post_trem_math` in emitted tests");
    let (prefix, post_section) = emitted.tests_rs.split_at(post_pos);
    assert!(post_section.contains(".tmod("), "expected `post_trem_math` to use `.tmod(`");
    let mutated_tests = format!("{prefix}{}", post_section.replacen(".tmod(", ".emod(", 1));
    assert_ne!(mutated_tests, emitted.tests_rs);
    let bad_crate = format!("{src}\n{mutated_tests}\n");
    let bad_out = compile_and_run_test(tmp.path(), "rem_bad", &bad_crate, &["--test"]);
    let bad_stdout = String::from_utf8_lossy(&bad_out.stdout);
    assert!(
        !bad_out.status.success(),
        "negative control MUST fail when `%` is mis-lowered to Euclidean `emod`, got:\n{bad_stdout}"
    );
    assert!(
        bad_stdout.contains("postcondition failed for `trem_math`"),
        "expected postcondition failure on `trem_math`, got:\n{bad_stdout}"
    );
}

#[test]
fn no_panic_catches_panics_and_may_panic_permits_them() {
    let src = r#"
#[cfg_attr(anneal, anneal::spec(ensures(|ret| ret == a)))]
pub fn panics_when_zero(a: u8) -> u8 {
    assert!(a != 0);
    a
}

#[cfg_attr(anneal, anneal::spec(may_panic, ensures(|ret| ret == a)))]
pub fn allowed_to_panic(a: u8) -> u8 {
    assert!(a != 0);
    a
}
"#;
    let sources = vec![Source { label: "panic.rs".into(), text: src.into(), module: Vec::new() }];
    let emitted = emit_ok(&sources, &EmitChecksOptions { cases: 16, ..Default::default() });

    let tmp = TempDir::new("panic-effect");
    let test_crate = format!("{src}\n{}\n", emitted.tests_rs);
    let out = compile_and_run_test(tmp.path(), "panic_tests", &test_crate, &["--test"]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(!out.status.success(), "expected `panics_when_zero` to fail:\n{stdout}");
    assert!(
        stdout.contains("test anneal_checks_tests::prop_allowed_to_panic ... ok"),
        "expected `may_panic` function to pass:\n{stdout}"
    );
    assert!(
        stdout.contains("test anneal_checks_tests::prop_panics_when_zero ... FAILED")
            && stdout.contains("`no_panic` violated"),
        "expected `no_panic` function to fail with `no_panic` diagnostic:\n{stdout}"
    );
}

#[test]
fn quantifiers_and_non_executable_clauses_reported_as_unchecked() {
    let src = r#"
#[cfg_attr(anneal, anneal::spec(
    requires(x < 200u8),
    ensures(|ret| ret >= x),
    ensures(|ret| forall(|k: u8| k <= ret || k > ret)),
    max_steps = 40
))]
pub fn inc_with_quant(x: u8) -> u8 { x + 1 }

#[cfg_attr(anneal, anneal::spec(
    requires(exists(|k: u8| math(k) == math(x))),
    ensures(|ret| ret == x)
))]
pub fn req_with_quant(x: u8) -> u8 { x }

#[cfg_attr(anneal, anneal::spec(may_diverge, ensures(|ret| ret == x)))]
pub fn maybe_loops(x: u8) -> u8 { x }
"#;
    let sources = vec![Source { label: "quant.rs".into(), text: src.into(), module: Vec::new() }];
    // Profile v1 Lean lowering rejects quantifiers; `emit-checks` accepts
    // syntactically valid quantifier clauses and reports them as unchecked.
    assert!(
        lower(&sources).is_err(),
        "expected Profile v1 Lean lowering to reject quantifier clauses"
    );
    let emitted = emit_ok(&sources, &EmitChecksOptions { cases: 32, ..Default::default() });

    let kinds: Vec<(&str, &str, &str)> = emitted
        .unchecked_clauses
        .iter()
        .map(|u| (u.function.as_str(), u.clause_kind.as_str(), u.clause_role.as_str()))
        .collect();
    assert!(
        kinds.contains(&("inc_with_quant", "quantifier", "ensures")),
        "missing quantifier ensures report: {kinds:?}"
    );
    assert!(
        kinds.contains(&("inc_with_quant", "max_steps", "max_steps")),
        "missing max_steps report: {kinds:?}"
    );
    assert!(
        kinds.contains(&("req_with_quant", "quantifier", "requires")),
        "missing quantifier requires report: {kinds:?}"
    );
    assert!(
        kinds.contains(&("maybe_loops", "may_diverge", "effect")),
        "missing may_diverge report: {kinds:?}"
    );

    let report: Value = serde_json::from_str(&emitted.report_json).unwrap();
    // 4 explicit non-executable clauses (`quantifier` x2, `max_steps`,
    // `may_diverge`) plus uniform `terminates` caveats on the 2 terminating
    // functions (`inc_with_quant`, `req_with_quant`).
    assert_eq!(report["unchecked_clauses"].as_array().unwrap().len(), 6);
    assert!(kinds.contains(&("inc_with_quant", "terminates", "effect")));
    assert!(kinds.contains(&("req_with_quant", "terminates", "effect")));
    assert!(!kinds.contains(&("maybe_loops", "terminates", "effect")));
    // Quantifier-only `requires` must still report `has_requires: true`.
    let req_entry = report["functions"]
        .as_array()
        .unwrap()
        .iter()
        .find(|f| f["function"] == "req_with_quant")
        .unwrap();
    assert_eq!(req_entry["has_requires"], true);

    // Compile and run the generated harness: `inc_with_quant` executes its
    // executable `requires`/`ensures`, while `req_with_quant` and `maybe_loops`
    // are safely ignored so unchecked preconditions / divergence never produce
    // spurious failures or hangs.
    let tmp = TempDir::new("quant-tests");
    let test_crate = format!("{src}\n{}\n", emitted.tests_rs);
    let out = compile_and_run_test(tmp.path(), "quant_bin", &test_crate, &["--test"]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(out.status.success(), "quantifier harness failed:\n{stdout}");
    assert!(
        stdout.contains("1 passed; 0 failed; 2 ignored"),
        "expected 1 passed and 2 ignored, got:\n{stdout}"
    );
}

#[test]
fn pure_helpers_control_flow_and_integer_methods_compile_and_pass() {
    let src = r#"
#[allow(dead_code)]
#[cfg_attr(anneal, anneal::pure)]
fn clamp_byte(x: u16) -> u8 {
    if x > 255u16 { 255u8 } else { x as u8 }
}

#[cfg_attr(anneal, anneal::spec(ensures(|ret| ret == clamp_byte(x))))]
pub fn to_clamped_u8(x: u16) -> u8 {
    if x > 255 { 255 } else { x as u8 }
}

#[cfg_attr(anneal, anneal::spec(ensures(|ret| {
    let lo = x & 0x0Fu8;
    ret == match lo {
        0u8 => 10u8,
        n @ 1u8..=7u8 if n > 3u8 => n,
        1u8..=3u8 => 1u8,
        _ => lo,
    }
})))]
pub fn match_and_let(x: u8) -> u8 {
    let lo = x & 0x0F;
    match lo {
        0 => 10,
        4..=7 => lo,
        1..=3 => 1,
        _ => lo,
    }
}

#[cfg_attr(anneal, anneal::spec(
    requires(d != 0u16),
    ensures(|ret| ret == x.div_ceil(d) && (x.is_power_of_two() ==> ret >= 1u16))
))]
pub fn div_ceil_check(x: u16, d: u16) -> u16 { x.div_ceil(d) }

#[cfg_attr(anneal, anneal::spec(ensures(|ret|
    ret == x.rotate_left(k).swap_bytes().reverse_bits()
)))]
pub fn bit_mix(x: u16, k: u32) -> u16 {
    x.rotate_left(k).swap_bytes().reverse_bits()
}

#[cfg_attr(anneal, anneal::spec(ensures(|ret|
    ret == x.count_ones().wrapping_add(x.leading_zeros()).wrapping_add(x.trailing_zeros())
)))]
pub fn bit_counts(x: u32) -> u32 {
    x.count_ones().wrapping_add(x.leading_zeros()).wrapping_add(x.trailing_zeros())
}

#[cfg_attr(anneal, anneal::spec(ensures(|ret|
    ret == a.midpoint(b) && matches!(a.signum(), -1i16 | 0i16 | 1i16)
)))]
pub fn signed_mid(a: i16, b: i16) -> i16 { a.midpoint(b) }

#[cfg_attr(anneal, anneal::spec(ensures(|ret|
    ret == if b.is_ascii_lowercase() { b.to_ascii_uppercase() } else { b }
)))]
pub fn ascii_up(b: u8) -> u8 { b.to_ascii_uppercase() }

pub trait Meta {
    fn from_count(elems: usize) -> Self;
}

impl Meta for usize {
    #[cfg_attr(anneal, anneal::spec(ensures(|ret| ret == elems)))]
    fn from_count(elems: usize) -> Self { elems }
}
"#;
    let sources = vec![Source { label: "rich.rs".into(), text: src.into(), module: Vec::new() }];
    let emitted = emit_ok(&sources, &EmitChecksOptions { cases: 32, ..Default::default() });

    let tmp = TempDir::new("rich-methods");
    let test_crate = format!("{src}\n{}\n", emitted.tests_rs);
    let out = compile_and_run_test(tmp.path(), "rich_bin", &test_crate, &["--test"]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        out.status.success(),
        "rich methods harness failed:\nstdout:\n{stdout}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(
        stdout.contains("8 passed; 0 failed"),
        "expected all 8 rich-method tests to pass, got:\n{stdout}"
    );
}

#[test]
fn cli_emit_checks_out_dir_check_and_proptest_mode() {
    let bin = env!("CARGO_BIN_EXE_anneal-spec-lower");
    let tmp = TempDir::new("cli-emit-checks");
    let src_path = tmp.path().join("sample.rs");
    let out_dir = tmp.path().join("out");
    let prop_dir = tmp.path().join("proptest_out");
    fs::write(&src_path, FIDELITY_CORPUS).unwrap();

    // --help exits 0.
    let help = Command::new(bin).args(["emit-checks", "--help"]).output().unwrap();
    assert!(help.status.success());
    assert!(String::from_utf8_lossy(&help.stdout).contains("--harness"));

    // --out-dir writes all three deterministic outputs.
    let gen = Command::new(bin)
        .args([
            "emit-checks",
            "--seed",
            "0xdead_beef",
            "--cases",
            "32",
            "--out-dir",
            out_dir.to_str().unwrap(),
            src_path.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        gen.status.success(),
        "emit-checks --out-dir failed: {}",
        String::from_utf8_lossy(&gen.stderr)
    );
    for name in ["anneal_checks_wrappers.rs", "anneal_checks_tests.rs", "anneal_checks_report.json"]
    {
        assert!(out_dir.join(name).is_file(), "missing output `{name}`");
    }
    for name in ["anneal_checks_wrappers.rs", "anneal_checks_tests.rs"] {
        let generated = fs::read_to_string(out_dir.join(name)).unwrap();
        assert!(
            generated.starts_with("// Generated by `anneal-spec-lower emit-checks`."),
            "{name} missing generated header"
        );
        assert!(!generated.contains("Copyright"), "{name} retained copyright header");
        assert!(!generated.contains("The Fuchsia Authors"), "{name} retained Fuchsia header");
    }

    // --check passes when fresh.
    let fresh = Command::new(bin)
        .args([
            "emit-checks",
            "--seed",
            "0xdead_beef",
            "--cases",
            "32",
            "--check",
            out_dir.to_str().unwrap(),
            src_path.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(fresh.status.success());

    // --check fails (exit 1) when stale.
    let wrappers = out_dir.join("anneal_checks_wrappers.rs");
    let mut text = fs::read_to_string(&wrappers).unwrap();
    text.push_str("// stale\n");
    fs::write(&wrappers, text).unwrap();
    let stale = Command::new(bin)
        .args([
            "emit-checks",
            "--seed",
            "0xdead_beef",
            "--cases",
            "32",
            "--check",
            out_dir.to_str().unwrap(),
            src_path.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert_eq!(stale.status.code(), Some(1));

    // `--harness proptest` emits `proptest::proptest!` blocks with the
    // configured case count.
    let prop = Command::new(bin)
        .args([
            "emit-checks",
            "--harness",
            "proptest",
            "--cases",
            "64",
            "--target",
            "add_wrap_cast",
            "--out-dir",
            prop_dir.to_str().unwrap(),
            src_path.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        prop.status.success(),
        "proptest mode failed: {}",
        String::from_utf8_lossy(&prop.stderr)
    );
    let prop_rs = fs::read_to_string(prop_dir.join("anneal_checks_tests.rs")).unwrap();
    assert!(prop_rs.contains("proptest::proptest!"));
    assert!(prop_rs.contains("ProptestConfig::with_cases(64)"));
    assert!(prop_rs.contains("fn prop_add_wrap_cast("));

    // Usage error exits 2.
    let bad = Command::new(bin).args(["emit-checks", "--harness", "bogus"]).output().unwrap();
    assert_eq!(bad.status.code(), Some(2));
}

#[test]
fn unsafe_safety_requires_vacuous_ok_never_and_external_spec() {
    let impl_src = r#"
pub unsafe fn checked_scale(x: u8, k: u8) -> u8 {
    x * k
}

pub fn noop() {}

pub fn always_abort() -> ! {
    panic!("expected abort")
}

pub fn never_called(_x: u8) -> u8 {
    0
}
"#;
    let spec_src = r#"
anneal::external_spec! {
    #[anneal::spec(
        safety_requires(no_overflow_mul(x, k)),
        requires(k > 0u8),
        ensures(|ret| math(ret) == math(x) * math(k)),
        ensures(|ret| forall(|z: u8| z <= ret || z > ret))
    )]
    unsafe fn checked_scale(x: u8, k: u8) -> u8;

    #[anneal::spec(ensures(|ret| ret == ()))]
    fn noop();

    #[anneal::spec(may_panic)]
    fn always_abort() -> !;

    #[anneal::spec(requires(false), ensures(|ret| ret == 1u8), vacuous_ok = "empty domain test")]
    fn never_called(_x: u8) -> u8;
}
"#;
    let sources =
        vec![Source { label: "ext.rs".into(), text: spec_src.into(), module: Vec::new() }];
    let emitted = emit_ok(&sources, &EmitChecksOptions { cases: 16, ..Default::default() });
    assert!(
        emitted
            .unchecked_clauses
            .iter()
            .any(|u| u.function == "checked_scale" && u.clause_kind == "quantifier"),
        "expected external_spec quantifier to be reported: {:?}",
        emitted.unchecked_clauses
    );
    assert!(emitted.wrappers_rs.contains("pub unsafe fn checked_checked_scale"));

    let tmp = TempDir::new("ext-special");
    let test_crate = format!("{impl_src}\n{}\n", emitted.tests_rs);
    let out = compile_and_run_test(tmp.path(), "ext_bin", &test_crate, &["--test"]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        out.status.success(),
        "external/special harness failed:\nstdout:\n{stdout}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(
        stdout.contains("4 passed; 0 failed"),
        "expected all 4 special tests to pass, got:\n{stdout}"
    );
}

#[test]
fn external_spec_quantifier_in_non_root_module_and_after_mod_block() {
    let spec_src = r#"
anneal::external_spec! {
    mod a {
        #[anneal::spec(ensures(|ret| ret == x))]
        fn in_mod(x: u8) -> u8;
    }

    #[anneal::spec(
        requires(x > 0u8),
        requires(exists(|k: u8| math(k) == math(x))),
        ensures(|ret| ret == 0u8)
    )]
    fn after_mod(x: u8) -> u8;
}
"#;
    // Non-root module path: `external_spec!` still resolves from crate root.
    let sources = vec![Source {
        label: "specs/ext.rs".into(),
        text: spec_src.into(),
        module: vec!["specs".into()],
    }];
    let emitted = emit_ok(&sources, &EmitChecksOptions { cases: 16, ..Default::default() });
    let report: Value = serde_json::from_str(&emitted.report_json).unwrap();
    let fns = report["functions"].as_array().unwrap();
    let after = fns
        .iter()
        .find(|f| f["function"] == "after_mod")
        .expect("expected root-resolved `after_mod`");
    assert!(
        after["harness_skipped_reason"].as_str().is_some(),
        "expected `after_mod` harness to be skipped due to unchecked quantifier requires"
    );
    assert_eq!(after["wrapper_post_checked"], false);
    assert!(
        emitted.unchecked_clauses.iter().any(|u| {
            u.function == "after_mod"
                && u.clause_kind == "quantifier"
                && u.clause_role == "requires"
        }),
        "expected quantifier requires recorded under `after_mod`: {:?}",
        emitted.unchecked_clauses
    );

    // Verify wrapper checks the executable precondition subset (`x > 0`) but
    // does NOT falsely blame the callee with a postcondition panic when the
    // precondition had an unchecked quantifier.
    let driver = format!(
        r#"
pub mod a {{
    pub fn in_mod(x: u8) -> u8 {{ x }}
}}
pub fn after_mod(x: u8) -> u8 {{ x }}
{wrappers}

fn main() {{
    use anneal_checks_wrappers::*;
    assert_eq!(checked_a__in_mod(7), 7);
    assert_eq!(checked_after_mod(5), 5);
    let pre_fail = std::panic::catch_unwind(|| checked_after_mod(0));
    assert!(pre_fail.is_err(), "executable requires subset `x > 0` must still panic");
}}
"#,
        wrappers = emitted.wrappers_rs
    );
    let tmp = TempDir::new("ext-nonroot-quant");
    let out = compile_and_run_test(
        tmp.path(),
        "ext_nonroot_driver",
        &driver,
        &["--cfg", "anneal_checks"],
    );
    assert!(
        out.status.success(),
        "wrapper driver failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
}

#[test]
fn bare_and_ensures_default_terminates_report_identically_and_zerocopy_shapes_pass() {
    let src = r#"
#[cfg_attr(anneal, anneal::spec(ensures(|ret| ret == x)))]
pub fn implicit_term(x: usize) -> usize { x }

#[cfg_attr(anneal, anneal::spec)]
pub fn bare_spec_term(x: usize) -> usize { x }

pub trait PointerMetadata {
    fn from_elem_count(elems: usize) -> Self;
}

impl PointerMetadata for usize {
    #[cfg_attr(anneal, anneal::spec(max_steps = 2, ensures(|ret| ret == elems)))]
    fn from_elem_count(elems: usize) -> Self { elems }
}

pub mod layout {
    #[cfg_attr(anneal, anneal::spec(
        requires(no_overflow_add(a, b)),
        ensures(|ret| math(ret) == math(a) + math(b))
    ))]
    pub unsafe fn add_scaled_metadata(a: usize, b: usize) -> usize { a + b }
}
"#;
    let sources =
        vec![Source { label: "zc_shape.rs".into(), text: src.into(), module: Vec::new() }];
    let emitted = emit_ok(&sources, &EmitChecksOptions { cases: 32, ..Default::default() });
    let report: Value = serde_json::from_str(&emitted.report_json).unwrap();
    let fns = report["functions"].as_array().unwrap();
    let kinds_for = |name: &str| -> Vec<String> {
        fns.iter().find(|f| f["function"] == name).unwrap()["unchecked_clauses"]
            .as_array()
            .unwrap()
            .iter()
            .map(|u| u["clause_kind"].as_str().unwrap().to_string())
            .collect()
    };
    assert_eq!(kinds_for("implicit_term"), vec!["terminates"]);
    assert_eq!(kinds_for("bare_spec_term"), vec!["terminates"]);

    let tmp = TempDir::new("zc-shapes");
    let test_crate = format!("{src}\n{}\n", emitted.tests_rs);
    let out = compile_and_run_test(tmp.path(), "zc_shapes_bin", &test_crate, &["--test"]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        out.status.success(),
        "zerocopy-shape harness failed:\nstdout:\n{stdout}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stderr),
    );
    assert!(stdout.contains("4 passed; 0 failed"), "expected all 4 tests to pass, got:\n{stdout}");
}

#[test]
fn proptest_harness_compiles_on_edition_2021_with_never_and_vacuous_ok() {
    let impl_src = r#"
pub fn add_wrap(a: i8, b: i8) -> i8 { a.wrapping_add(b) }
pub fn always_abort_arg(_x: u8) -> ! { panic!("expected abort") }
pub fn always_abort_zero() -> ! { panic!("expected abort") }
pub fn vacuous_fn(_x: u8) -> u8 { 0 }
"#;
    let spec_src = r#"
anneal::external_spec! {
    #[anneal::spec(ensures(|ret| ret == a.wrapping_add(b)))]
    fn add_wrap(a: i8, b: i8) -> i8;

    #[anneal::spec(may_panic)]
    fn always_abort_arg(_x: u8) -> !;

    #[anneal::spec(may_panic)]
    fn always_abort_zero() -> !;

    #[anneal::spec(
        requires(false),
        ensures(|ret| ret == 1u8),
        vacuous_ok = "unsatisfiable precondition must not fail proptest rejects",
    )]
    fn vacuous_fn(_x: u8) -> u8;
}
"#;
    let sources = vec![Source { label: "pt.rs".into(), text: spec_src.into(), module: Vec::new() }];
    let emitted = emit_ok(
        &sources,
        &EmitChecksOptions { harness: HarnessMode::Proptest, cases: 8, ..Default::default() },
    );
    assert!(
        emitted.tests_rs.contains("if !pre_vacuous_fn(__anneal_p0___x) { return Ok(()); }"),
        "expected `vacuous_ok` proptest to return `Ok(())` rather than `prop_assume!`"
    );
    assert!(
        emitted
            .tests_rs
            .contains("no generated inputs satisfied precondition for `always_abort_zero`"),
        "expected zero-arity proptest without `vacuous_ok` to assert precondition satisfiability"
    );

    // Compile a minimal `proptest` stub crate as an external rlib and compile
    // + run the emitted proptest harness on `--edition=2021` with
    // `--extern proptest=...`, exercising real external-crate macro resolution
    // and reject-limit enforcement.
    let proptest_stub = r#"
pub mod prelude {
    pub struct ProptestConfig { pub cases: u32 }
    impl ProptestConfig {
        pub fn with_cases(cases: u32) -> Self { Self { cases } }
    }
    pub fn any<T: Default>() -> T { T::default() }
}

#[derive(Debug)]
pub enum TestCaseError {
    Reject(&'static str),
    Fail(String),
}

#[macro_export]
macro_rules! prop_assume {
    ($cond:expr) => {
        if !$cond {
            return Err($crate::TestCaseError::Reject("assume"));
        }
    };
}

#[macro_export]
macro_rules! prop_assert {
    ($cond:expr) => {
        if !$cond {
            return Err($crate::TestCaseError::Fail("prop_assert failed".to_string()));
        }
    };
    ($cond:expr, $($msg:tt)+) => {
        if !$cond {
            return Err($crate::TestCaseError::Fail(format!($($msg)+)));
        }
    };
}

#[macro_export]
macro_rules! proptest {
    (
        #![proptest_config($cfg:expr)]
        #[test]
        fn $name:ident($($arg:ident in $strat:expr),* $(,)?) $body:block
    ) => {
        #[test]
        fn $name() {
            let cfg = $cfg;
            let mut rejects = 0u32;
            for _ in 0..cfg.cases {
                let run = || -> Result<(), $crate::TestCaseError> {
                    $(let $arg = $strat;)*
                    $body
                    Ok(())
                };
                match run() {
                    Ok(()) => {}
                    Err($crate::TestCaseError::Reject(_)) => {
                        rejects += 1;
                        assert!(rejects < cfg.cases, "Too many global rejects");
                    }
                    Err($crate::TestCaseError::Fail(msg)) => panic!("{msg}"),
                }
            }
        }
    };
}
"#;
    let tmp = TempDir::new("proptest-ed2021");
    let stub_rs = tmp.path().join("proptest_stub.rs");
    let stub_rlib = tmp.path().join("libproptest.rlib");
    fs::write(&stub_rs, proptest_stub).unwrap();
    let build_stub = Command::new(rustc_bin())
        .args(["--edition=2021", "--crate-type=lib", "--crate-name=proptest"])
        .arg(&stub_rs)
        .arg("-o")
        .arg(&stub_rlib)
        .output()
        .expect("build proptest stub");
    assert!(
        build_stub.status.success(),
        "proptest stub failed to compile:\n{}",
        String::from_utf8_lossy(&build_stub.stderr)
    );
    let extern_arg = format!("proptest={}", stub_rlib.display());
    let test_crate = format!("{impl_src}\n{}\n", emitted.tests_rs);
    let out = compile_and_run_test(
        tmp.path(),
        "pt_bin",
        &test_crate,
        &["--test", "--extern", &extern_arg],
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        out.status.success(),
        "proptest shim harness failed:\nstdout:\n{stdout}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stderr),
    );
    assert!(
        stdout.contains("4 passed; 0 failed"),
        "expected all 4 proptest tests to pass, got:\n{stdout}"
    );
}

#[test]
fn quantifier_syntax_errors_pure_helper_shadowing_and_slug_collisions() {
    // 1. Malformed tokens inside a quantifier clause fail closed rather than
    //    being silently blanked.
    let bad_quant = r#"
#[cfg_attr(anneal, anneal::spec(ensures(|ret| forall(not a binder!))))]
pub fn bad_q(x: u8) -> u8 { x }
"#;
    let bad_sources =
        vec![Source { label: "bad_q.rs".into(), text: bad_quant.into(), module: Vec::new() }];
    let bad_errs = emit_checks(&bad_sources, &EmitChecksOptions::default())
        .expect_err("malformed quantifier must fail closed");
    assert!(
        bad_errs.iter().any(|e| e.diag.code == "E_ANNEAL_SPEC_SYNTAX"),
        "expected E_ANNEAL_SPEC_SYNTAX, got {:?}",
        bad_errs.iter().map(|e| e.diag.code).collect::<Vec<_>>()
    );

    // 2. A declared `#[anneal::pure]` helper named `exists` is NOT blanked as
    //    a quantifier; it lowers and executes normally.
    let pure_named_exists = r#"
#[allow(dead_code)]
#[cfg_attr(anneal, anneal::pure)]
fn exists(x: u8) -> bool { x > 0u8 }

#[cfg_attr(anneal, anneal::spec(ensures(|ret| ret == exists(x))))]
pub fn is_nonzero(x: u8) -> bool { x > 0 }
"#;
    let pure_sources = vec![Source {
        label: "pure_exists.rs".into(),
        text: pure_named_exists.into(),
        module: Vec::new(),
    }];
    let emitted_pure =
        emit_ok(&pure_sources, &EmitChecksOptions { cases: 16, ..Default::default() });
    assert!(
        !emitted_pure.unchecked_clauses.iter().any(|u| u.clause_kind == "quantifier"),
        "pure helper named `exists` must not be misclassified as a quantifier: {:?}",
        emitted_pure.unchecked_clauses
    );
    let tmp = TempDir::new("pure-exists");
    let test_crate = format!("{pure_named_exists}\n{}\n", emitted_pure.tests_rs);
    let out = compile_and_run_test(tmp.path(), "pure_exists_bin", &test_crate, &["--test"]);
    assert!(
        out.status.success(),
        "pure `exists` helper harness failed:\n{}",
        String::from_utf8_lossy(&out.stdout)
    );

    // 3. Distinct item paths with explicit claims whose mangled check slugs
    //    collide (`a::b` and `a__b`) fail closed with
    //    `E_ANNEAL_CHECK_NAME_COLLISION` rather than emitting duplicate items.
    let colliding = r#"
pub mod a {
    #[cfg_attr(anneal, anneal::spec(claim = "c_mod", ensures(|ret| ret == x)))]
    pub fn b(x: u8) -> u8 { x }
}

#[cfg_attr(anneal, anneal::spec(claim = "c_root", ensures(|ret| ret == x)))]
pub fn a__b(x: u8) -> u8 { x }
"#;
    let col_sources =
        vec![Source { label: "collide.rs".into(), text: colliding.into(), module: Vec::new() }];
    let col_errs = emit_checks(&col_sources, &EmitChecksOptions::default())
        .expect_err("colliding mangled check slugs must fail closed");
    assert!(
        col_errs.iter().any(|e| e.diag.code == "E_ANNEAL_CHECK_NAME_COLLISION"),
        "expected E_ANNEAL_CHECK_NAME_COLLISION, got {:?}",
        col_errs.iter().map(|e| e.diag.code).collect::<Vec<_>>()
    );

    // 4. Empty `||` return binder in `ensures(|| forall(...))` mirrors
    //    `parse::parse_ensures` and is accepted as an unchecked quantifier.
    let empty_binder = r#"
#[cfg_attr(anneal, anneal::spec(
    ensures(|ret| ret == x),
    ensures(|| forall(|k: u8| k <= 255u8))
))]
pub fn empty_ensures_binder(x: u8) -> u8 { x }
"#;
    let empty_sources = vec![Source {
        label: "empty_binder.rs".into(),
        text: empty_binder.into(),
        module: Vec::new(),
    }];
    let emitted_empty =
        emit_ok(&empty_sources, &EmitChecksOptions { cases: 16, ..Default::default() });
    assert!(
        emitted_empty.unchecked_clauses.iter().any(|u| {
            u.function == "empty_ensures_binder"
                && u.clause_kind == "quantifier"
                && u.clause_role == "ensures"
        }),
        "expected `ensures(|| forall(...))` to be recorded as an unchecked quantifier: {:?}",
        emitted_empty.unchecked_clauses
    );

    // 5. Parameters or `let` bindings named `exists`/`forall` used with `||`
    //    or `if ... { ... }` are valid profile v1 expressions and must not be
    //    misclassified as quantifiers.
    let ident_names = r#"
#[cfg_attr(anneal, anneal::spec(ensures(|ret| ret == (exists || y))))]
pub fn bool_or_exists(exists: bool, y: bool) -> bool { exists || y }

#[cfg_attr(anneal, anneal::spec(ensures(|ret| {
    let forall = flag;
    ret == if forall { 1u8 } else { 2u8 }
})))]
pub fn if_let_forall(flag: bool) -> u8 { if flag { 1 } else { 2 } }
"#;
    let ident_sources = vec![Source {
        label: "ident_names.rs".into(),
        text: ident_names.into(),
        module: Vec::new(),
    }];
    assert!(lower(&ident_sources).is_ok(), "Lean lowering should accept `exists`/`forall` idents");
    let emitted_ident =
        emit_ok(&ident_sources, &EmitChecksOptions { cases: 16, ..Default::default() });
    assert!(
        !emitted_ident.unchecked_clauses.iter().any(|u| u.clause_kind == "quantifier"),
        "variables named `exists`/`forall` must not be misclassified as quantifiers: {:?}",
        emitted_ident.unchecked_clauses
    );
    let tmp_ident = TempDir::new("ident-quant-names");
    let ident_crate = format!("{ident_names}\n{}\n", emitted_ident.tests_rs);
    let ident_out = compile_and_run_test(tmp_ident.path(), "ident_bin", &ident_crate, &["--test"]);
    let ident_stdout = String::from_utf8_lossy(&ident_out.stdout);
    assert!(
        ident_out.status.success() && ident_stdout.contains("2 passed; 0 failed"),
        "expected both `exists`/`forall` ident tests to pass:\nstdout:\n{ident_stdout}\nstderr:\n{}",
        String::from_utf8_lossy(&ident_out.stderr)
    );
}

#[test]
fn no_std_wrappers_and_real_zerocopy_first_customer_compile_and_pass() {
    // 1. Verify emitted `#[cfg(anneal_checks)]` wrappers compile cleanly in a
    //    `#![no_std]` library crate under `-D warnings` (exercising `MathInt`,
    //    `min`/`max`/`clamp`, `no_panic`, and trait-impl items).
    let no_std_body = r#"
/// Bounded add fixture.
#[cfg_attr(anneal, anneal::spec(
    requires(no_overflow_add(a, b)),
    ensures(|ret| math(ret) == math(a) + math(b) && ret == a.wrapping_add(b).clamp(0u8, 255u8))
))]
pub fn bounded_add(a: u8, b: u8) -> u8 { a + b }

/// PointerMetadata fixture trait.
pub trait PointerMetadata {
    /// From count.
    fn from_elem_count(elems: usize) -> Self;
    /// To count.
    fn to_elem_count(self) -> usize;
}

impl PointerMetadata for usize {
    #[cfg_attr(anneal, anneal::spec(max_steps = 2, ensures(|ret| ret == elems)))]
    fn from_elem_count(elems: usize) -> Self { elems }

    #[cfg_attr(anneal, anneal::spec(max_steps = 2, ensures(|count| count == self)))]
    fn to_elem_count(self) -> usize { self }
}
"#;
    let sources =
        vec![Source { label: "nostd.rs".into(), text: no_std_body.into(), module: Vec::new() }];
    let emitted = emit_ok(&sources, &EmitChecksOptions { cases: 16, ..Default::default() });
    let tmp = TempDir::new("nostd-wrappers");
    let lib_rs = tmp.path().join("nostd_lib.rs");
    let lib_rlib = tmp.path().join("libnostd_lib.rlib");
    let crate_src = format!(
        "#![no_std]\n#![deny(missing_docs, unused_qualifications)]\n//! Test crate.\n\
         {no_std_body}\n{}\n",
        emitted.wrappers_rs
    );
    fs::write(&lib_rs, &crate_src).unwrap();
    let compile = Command::new(rustc_bin())
        .args([
            "--edition=2021",
            "--crate-type=lib",
            "--crate-name=nostd_lib",
            "-D",
            "warnings",
            "--check-cfg=cfg(anneal)",
            "--check-cfg=cfg(anneal_checks)",
            "--cfg",
            "anneal_checks",
        ])
        .arg(&lib_rs)
        .arg("-o")
        .arg(&lib_rlib)
        .output()
        .expect("invoke rustc for #![no_std] wrapper crate");
    assert!(
        compile.status.success(),
        "#![no_std] wrapper crate failed to compile:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&compile.stdout),
        String::from_utf8_lossy(&compile.stderr),
    );

    // 2. Real `zerocopy` first-customer smoke test: when `zerocopy/src` is
    //    present (via `ANNEAL_ZEROCOPY_ROOT`, `/opt/zerocopy-dogfood`, or a
    //    sibling checkout), emit checks directly from verbatim `zerocopy/src`
    //    files and compile the verbatim `<usize as PointerMetadata>` wrappers
    //    in `#![no_std]` mode and execute their generated property tests.
    let zc_src = std::env::var_os("ANNEAL_ZEROCOPY_ROOT")
        .map(|r| PathBuf::from(r).join("src"))
        .filter(|p| p.is_dir())
        .or_else(|| {
            let opt = PathBuf::from("/opt/zerocopy-dogfood/zerocopy/src");
            opt.is_dir().then_some(opt)
        })
        .unwrap_or_else(|| Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../../zerocopy/src"));
    if zc_src.join("lib.rs").is_file() && zc_src.join("layout.rs").is_file() {
        let zc_lib_sources = vec![Source {
            label: "lib.rs".into(),
            text: fs::read_to_string(zc_src.join("lib.rs")).unwrap(),
            module: anneal_spec_lower::module_path("lib.rs"),
        }];
        let zc_emitted = emit_ok(
            &zc_lib_sources,
            &EmitChecksOptions {
                claim: Some("zc01_usize_pointer_metadata".into()),
                cases: 16,
                ..Default::default()
            },
        );
        let zc_report: Value = serde_json::from_str(&zc_emitted.report_json).unwrap();
        let zc_fns: Vec<&str> = zc_report["functions"]
            .as_array()
            .unwrap()
            .iter()
            .map(|f| f["function"].as_str().unwrap())
            .collect();
        assert_eq!(
            zc_fns,
            vec![
                "<usize as PointerMetadata>::from_elem_count",
                "<usize as PointerMetadata>::to_elem_count",
            ]
        );
        // Compile the verbatim `zerocopy` emitted wrappers in `#![no_std]`.
        let zc_nostd_rs = tmp.path().join("zc_nostd.rs");
        let zc_nostd_rlib = tmp.path().join("libzc_nostd.rlib");
        let zc_stub = format!(
            "#![no_std]\n#![deny(missing_docs, unused_qualifications)]\n//! Zerocopy stub.\n\
             /// PointerMetadata stub.\n\
             pub trait PointerMetadata {{\n\
                 /// From count.\n\
                 fn from_elem_count(elems: usize) -> Self;\n\
                 /// To count.\n\
                 fn to_elem_count(self) -> usize;\n\
             }}\n\
             impl PointerMetadata for usize {{\n\
                 fn from_elem_count(elems: usize) -> Self {{ elems }}\n\
                 fn to_elem_count(self) -> usize {{ self }}\n\
             }}\n{}\n",
            zc_emitted.wrappers_rs
        );
        fs::write(&zc_nostd_rs, &zc_stub).unwrap();
        let zc_compile = Command::new(rustc_bin())
            .args([
                "--edition=2021",
                "--crate-type=lib",
                "--crate-name=zc_nostd",
                "-D",
                "warnings",
                "--check-cfg=cfg(anneal_checks)",
                "--cfg",
                "anneal_checks",
            ])
            .arg(&zc_nostd_rs)
            .arg("-o")
            .arg(&zc_nostd_rlib)
            .output()
            .expect("compile verbatim zerocopy #![no_std] wrappers");
        assert!(
            zc_compile.status.success(),
            "verbatim zerocopy #![no_std] wrappers failed:\n{}",
            String::from_utf8_lossy(&zc_compile.stderr)
        );
        // Also execute the verbatim `zerocopy` emitted property tests.
        let zc_test_src = format!(
            "pub trait PointerMetadata {{\n\
                 fn from_elem_count(elems: usize) -> Self;\n\
                 fn to_elem_count(self) -> usize;\n\
             }}\n\
             impl PointerMetadata for usize {{\n\
                 fn from_elem_count(elems: usize) -> Self {{ elems }}\n\
                 fn to_elem_count(self) -> usize {{ self }}\n\
             }}\n{}\n",
            zc_emitted.tests_rs
        );
        let zc_test_out = compile_and_run_test(tmp.path(), "zc_props", &zc_test_src, &["--test"]);
        let zc_stdout = String::from_utf8_lossy(&zc_test_out.stdout);
        assert!(
            zc_test_out.status.success() && zc_stdout.contains("2 passed; 0 failed"),
            "verbatim zerocopy property tests failed:\nstdout:\n{zc_stdout}\nstderr:\n{}",
            String::from_utf8_lossy(&zc_test_out.stderr)
        );

        // Emit checks from verbatim `zerocopy/src/layout.rs` as well.
        let zc_layout_sources = vec![Source {
            label: "layout.rs".into(),
            text: fs::read_to_string(zc_src.join("layout.rs")).unwrap(),
            module: anneal_spec_lower::module_path("layout.rs"),
        }];
        let zc_layout_emitted =
            emit_ok(&zc_layout_sources, &EmitChecksOptions { cases: 16, ..Default::default() });
        assert!(
            zc_layout_emitted.wrappers_rs.contains("checked_layout__add_scaled_metadata"),
            "expected verbatim `layout::add_scaled_metadata` wrapper"
        );
    }
}

#[test]
fn quantifier_semantics_nostd_tests_high_arity_and_wide_pow2_edge_cases() {
    let tmp = TempDir::new("edge-cases-all");

    // 1. Empty `()` groups inside quantifier clauses (`is_power_of_two()`,
    //    `count_ones()`, unit `()`), binder named `exists`, and multi-byte
    //    UTF-8 comments inside quantifier clauses all succeed cleanly.
    let q_ok_src = r#"
#[cfg_attr(anneal, anneal::spec(
    ensures(|ret| /* café 🚀 */ forall(|exists: u8| exists.is_power_of_two() ==> exists.count_ones() == 1u32 && () == ())),
    ensures(|ret| ret == x)
))]
pub fn with_empty_groups_and_utf8(x: u8) -> u8 { x }
"#;
    let q_ok_sources =
        vec![Source { label: "q_ok.rs".into(), text: q_ok_src.into(), module: Vec::new() }];
    let q_ok = emit_ok(&q_ok_sources, &EmitChecksOptions { cases: 8, ..Default::default() });
    assert!(q_ok.unchecked_clauses.iter().any(|u| u.clause_kind == "quantifier"));

    // 2. Quantifier stubbing keeps `crate::analyze` semantic checks active:
    //    (a) `safety_requires(forall(...))` on a safe fn fails with
    //        `E_ANNEAL_SAFETY_REQUIRES_ON_SAFE_FN`.
    let safe_sr = r#"
#[cfg_attr(anneal, anneal::spec(safety_requires(forall(|k: u8| k == k)), ensures(|ret| ret == x)))]
pub fn bad_safe_sr(x: u8) -> u8 { x }
"#;
    let errs_sr = emit_checks(
        &[Source { label: "sr.rs".into(), text: safe_sr.into(), module: Vec::new() }],
        &EmitChecksOptions::default(),
    )
    .expect_err("safety_requires(forall(...)) on safe fn must fail");
    assert!(errs_sr.iter().any(|e| e.diag.code == "E_ANNEAL_SAFETY_REQUIRES_ON_SAFE_FN"));

    //    (b) `ensures(|x| forall(...))` shadowing `x` fails with
    //        `E_ANNEAL_SPEC_SHADOWING`.
    let shadow_q = r#"
#[cfg_attr(anneal, anneal::spec(ensures(|x| forall(|k: u8| k == x))))]
pub fn bad_shadow(x: u8) -> u8 { x }
"#;
    let errs_sh = emit_checks(
        &[Source { label: "sh.rs".into(), text: shadow_q.into(), module: Vec::new() }],
        &EmitChecksOptions::default(),
    )
    .expect_err("ensures binder shadowing param must fail");
    assert!(errs_sh.iter().any(|e| e.diag.code == "E_ANNEAL_SPEC_SHADOWING"));

    //    (c) `-> !` function whose only precondition is a quantifier succeeds
    //        (no spurious `E_ANNEAL_UNSATISFIABLE_NEVER_EFFECTS`).
    let never_q = r#"
#[cfg_attr(anneal, anneal::spec(requires(exists(|k: u8| math(k) == math(x)))))]
pub fn never_quant_pre(x: u8) -> ! { panic!("x={x}") }
"#;
    let emitted_never_q = emit_ok(
        &[Source { label: "nq.rs".into(), text: never_q.into(), module: Vec::new() }],
        &EmitChecksOptions::default(),
    );
    assert!(emitted_never_q.unchecked_clauses.iter().any(|u| {
        u.function == "never_quant_pre"
            && u.clause_kind == "quantifier"
            && u.clause_role == "requires"
    }));

    //    (d) Comma-only quantifier binder `forall(|,| ...)` fails closed.
    let comma_q = r#"
#[cfg_attr(anneal, anneal::spec(ensures(|ret| forall(|,| ret == ret))))]
pub fn bad_comma(x: u8) -> u8 { x }
"#;
    let errs_comma = emit_checks(
        &[Source { label: "comma.rs".into(), text: comma_q.into(), module: Vec::new() }],
        &EmitChecksOptions::default(),
    )
    .expect_err("forall(|,| ...) must fail closed");
    assert!(errs_comma.iter().any(|e| e.diag.code == "E_ANNEAL_SPEC_SYNTAX"));

    // 3. `external_spec!` bare `#[spec]` + bare `#[pure]` + trailing comma in
    //    `#[cfg_attr(anneal, anneal::pure,)]` + raw-ident pure param `r#type`.
    let ext_bare_spec = r#"
#[allow(dead_code)]
#[cfg_attr(anneal, anneal::pure,)]
fn id_raw(r#type: u8) -> u8 { r#type }

anneal::external_spec! {
    #[pure]
    fn exists(x: u8) -> bool { x > 0u8 }

    #[spec(ensures(|ret| ret == exists(x)))]
    fn ext_uses_pure_exists(x: u8) -> bool;

    #[spec(ensures(|ret| ret == id_raw(x)), ensures(|ret| forall(|k: u8| k <= ret || k > ret)))]
    fn ext_bare_quant(x: u8) -> u8;
}
"#;
    let ext_bare_impl = r#"
pub fn ext_uses_pure_exists(x: u8) -> bool { x > 0 }
pub fn ext_bare_quant(x: u8) -> u8 { x }
"#;
    let ext_emitted = emit_ok(
        &[Source { label: "ext_bare.rs".into(), text: ext_bare_spec.into(), module: Vec::new() }],
        &EmitChecksOptions { cases: 8, crate_path: String::new(), ..Default::default() },
    );
    assert!(
        !ext_emitted
            .unchecked_clauses
            .iter()
            .any(|u| u.function == "ext_uses_pure_exists" && u.clause_kind == "quantifier"),
        "external `#[pure] fn exists` must not be misclassified"
    );
    assert!(
        ext_emitted
            .unchecked_clauses
            .iter()
            .any(|u| u.function == "ext_bare_quant" && u.clause_kind == "quantifier"),
        "bare `#[spec]` quantifier in external_spec! must be recorded"
    );
    let ext_crate = format!("#![no_std]\n{ext_bare_impl}\n{}\n", ext_emitted.tests_rs);
    let ext_out = compile_and_run_test(tmp.path(), "ext_bare_nostd", &ext_crate, &["--test"]);
    let ext_stdout = String::from_utf8_lossy(&ext_out.stdout);
    assert!(
        ext_out.status.success() && ext_stdout.contains("2 passed; 0 failed"),
        "pure #![no_std] tests with bare external_spec + r#type failed:\n{ext_stdout}\n{}",
        String::from_utf8_lossy(&ext_out.stderr)
    );

    // 4. `MathInt::next_power_of_two` for `u128 > 2^127` yields exact `2^128`
    //    without panicking/wrapping, and `ilog2(0)` yields `-1` matching Lean.
    let math_driver = format!(
        r#"
#![no_std]
pub fn id_u8(x: u8) -> u8 {{ x }}
{wrappers}
extern crate std;
fn main() {{
    use anneal_checks_wrappers::rt::MathInt;
    assert_eq!(MathInt::from_u128(u128::MAX).next_power_of_two(128), MathInt::pow2(128));
    assert_eq!(MathInt::from_u128((1u128 << 127) + 1).next_power_of_two(128), MathInt::pow2(128));
    assert_eq!(MathInt::zero().next_power_of_two(128), MathInt::one());
    assert_eq!(MathInt::one().next_power_of_two(128), MathInt::one());
    assert_eq!(MathInt::zero().ilog2(8), MathInt::from_i128(-1));
    assert_eq!(MathInt::from_u128(8).ilog2(8), MathInt::from_u128(3));
}}
"#,
        wrappers = emit_ok(
            &[Source {
                label: "id.rs".into(),
                text: "#[cfg_attr(anneal, anneal::spec(ensures(|ret| ret == x)))] pub fn id_u8(x: u8) -> u8 { x }".into(),
                module: Vec::new(),
            }],
            &EmitChecksOptions { crate_path: String::new(), ..Default::default() },
        )
        .wrappers_rs
    );
    let math_out = compile_and_run_test(
        tmp.path(),
        "math_pow2_ilog2",
        &math_driver,
        &["--cfg", "anneal_checks"],
    );
    assert!(
        math_out.status.success(),
        "MathInt pow2/ilog2 check failed:\n{}",
        String::from_utf8_lossy(&math_out.stderr)
    );

    // 5. `-> !` with `no_panic` is NOT silently ignored: a satisfiable
    //    precondition catches the `no_panic` violation, while `vacuous_ok`
    //    with `requires(false)` passes cleanly.
    let never_np_src = r#"
#[cfg_attr(anneal, anneal::spec(requires(x > 0u8)))]
pub fn bad_never_np(x: u8) -> ! { panic!("boom {x}") }

#[cfg_attr(anneal, anneal::spec(requires(false), vacuous_ok = "unreachable domain"))]
pub fn vac_never_np(_x: u8) -> ! { panic!("unreachable") }
"#;
    let never_np = emit_ok(
        &[Source { label: "never_np.rs".into(), text: never_np_src.into(), module: Vec::new() }],
        &EmitChecksOptions { cases: 8, ..Default::default() },
    );
    let never_np_crate = format!("{never_np_src}\n{}\n", never_np.tests_rs);
    let never_np_out = compile_and_run_test(tmp.path(), "never_np", &never_np_crate, &["--test"]);
    let never_np_stdout = String::from_utf8_lossy(&never_np_out.stdout);
    assert!(
        !never_np_out.status.success()
            && never_np_stdout.contains("prop_vac_never_np ... ok")
            && never_np_stdout.contains("prop_bad_never_np ... FAILED")
            && never_np_stdout.contains("`no_panic` violated"),
        "expected `bad_never_np` to fail with no_panic and `vac_never_np` to pass:\n{never_np_stdout}"
    );

    // 6. 14-parameter function (`>= 13` params) compiles cleanly without
    //    hitting Rust's 12-tuple `Debug` limit, and a 3-parameter bug that
    //    triggers only at `(i8::MIN, i8::MIN, i8::MIN)` is caught with 0 PRNG
    //    cases via the diagonal/1D boundary sweeps.
    let high_arity_src = r#"
#[cfg_attr(anneal, anneal::spec(ensures(|ret| ret == a0.wrapping_add(a13))))]
pub fn arity_14(
    a0: u8, _a1: u8, _a2: u8, _a3: u8, _a4: u8, _a5: u8, _a6: u8,
    _a7: u8, _a8: u8, _a9: u8, _a10: u8, _a11: u8, _a12: u8, a13: u8,
) -> u8 {
    a0.wrapping_add(a13)
}

#[cfg_attr(anneal, anneal::spec(ensures(|ret| ret == 0i8)))]
pub fn min3_bug(a: i8, b: i8, c: i8) -> i8 {
    if a == i8::MIN && b == i8::MIN && c == i8::MIN { 1 } else { 0 }
}
"#;
    let hi = emit_ok(
        &[Source { label: "hi.rs".into(), text: high_arity_src.into(), module: Vec::new() }],
        &EmitChecksOptions { cases: 0, ..Default::default() },
    );
    let hi_crate = format!("{high_arity_src}\n{}\n", hi.tests_rs);
    let hi_out = compile_and_run_test(tmp.path(), "hi_arity", &hi_crate, &["--test"]);
    let hi_stdout = String::from_utf8_lossy(&hi_out.stdout);
    assert!(
        !hi_out.status.success()
            && hi_stdout.contains("prop_arity_14 ... ok")
            && hi_stdout.contains("prop_min3_bug ... FAILED"),
        "expected arity_14 to pass and min3_bug to fail via diagonal sweep:\n{hi_stdout}\n{}",
        String::from_utf8_lossy(&hi_out.stderr)
    );

    // 7. Injective Unicode identifier mangling (`α` vs `β` in `let` bindings
    //    and `#[anneal::pure]` parameters never collide or shadow).
    let unicode_src = r#"
#[allow(dead_code)]
#[cfg_attr(anneal, anneal::pure)]
fn unicode_sub(α: u8, β: u8) -> u8 { α.wrapping_sub(β) }

#[cfg_attr(anneal, anneal::spec(ensures(|ret| {
    let α = a;
    let β = b;
    ret == unicode_sub(α, β)
})))]
pub fn diff_u8(a: u8, b: u8) -> u8 { a.wrapping_sub(b) }
"#;
    let uni_emitted = emit_ok(
        &[Source { label: "uni.rs".into(), text: unicode_src.into(), module: Vec::new() }],
        &EmitChecksOptions { cases: 16, ..Default::default() },
    );
    let uni_crate = format!(
        "#![allow(confusable_idents, mixed_script_confusables)]\n{unicode_src}\n{}\n",
        uni_emitted.tests_rs
    );
    let uni_out = compile_and_run_test(tmp.path(), "uni_bin", &uni_crate, &["--test"]);
    let uni_stdout = String::from_utf8_lossy(&uni_out.stdout);
    assert!(
        uni_out.status.success() && uni_stdout.contains("1 passed; 0 failed"),
        "Unicode ident harness failed:\n{uni_stdout}\n{}",
        String::from_utf8_lossy(&uni_out.stderr)
    );

    // 8. Top-level `&&` quantifier splitting preserves executable sibling
    //    conjuncts and divisor guards without inverting `==>` polarity.
    let conj_src = r#"
#[cfg_attr(anneal, anneal::spec(
    ensures(|ret| ret == x && forall(|k: u8| k <= ret || k > ret))
))]
pub fn buggy_with_quant_conj(x: u8) -> u8 { x.wrapping_add(1) }

#[cfg_attr(anneal, anneal::spec(
    requires(d != 0u8 && exists(|k: u8| math(k) == math(d))),
    ensures(|ret| math(ret) == math(a / d))
))]
pub fn div_with_quant_pre(a: u8, d: u8) -> u8 { a / d }

#[cfg_attr(anneal, anneal::spec(
    ensures(|ret| forall(|k: u8| k == k) ==> ret == x)
))]
pub fn implies_quant_post(x: u8) -> u8 { x.wrapping_add(1) }
"#;
    let conj_emitted = emit_ok(
        &[Source { label: "conj.rs".into(), text: conj_src.into(), module: Vec::new() }],
        &EmitChecksOptions { cases: 16, ..Default::default() },
    );
    let conj_crate = format!("{conj_src}\n{}\n", conj_emitted.tests_rs);
    let conj_out = compile_and_run_test(tmp.path(), "conj_bin", &conj_crate, &["--test"]);
    let conj_stdout = String::from_utf8_lossy(&conj_out.stdout);
    assert!(
        !conj_out.status.success()
            && conj_stdout.contains("prop_buggy_with_quant_conj ... FAILED")
            && conj_stdout.contains("prop_implies_quant_post ... ok")
            && conj_stdout.contains("prop_div_with_quant_pre ... ignored"),
        "expected executable && conjunct to catch bug and ==> not to invert polarity:\n{conj_stdout}"
    );
    let conj_driver = format!(
        "{conj_src}\n{}\nfn main() {{\n\
             use anneal_checks_wrappers::*;\n\
             assert!(!pre_div_with_quant_pre(10, 0));\n\
             assert!(pre_div_with_quant_pre(10, 2));\n\
         }}\n",
        conj_emitted.wrappers_rs
    );
    let conj_wout =
        compile_and_run_test(tmp.path(), "conj_w", &conj_driver, &["--cfg", "anneal_checks"]);
    assert!(
        conj_wout.status.success(),
        "preserved `d != 0u8` conjunct in pre_ failed:\n{}",
        String::from_utf8_lossy(&conj_wout.stderr)
    );

    // 9. Strict `cfg_attr(anneal, ...)` filtering (non-`anneal` predicates are
    //    ignored) and `--crate-path` validation/child-mod path shifting.
    let inactive_cfg_src = r#"
anneal::external_spec! {
    #[cfg_attr(feature = "disabled", spec(requires(forall(|k: u8| k == k))))]
    #[spec(ensures(|ret| ret == x))]
    fn active_only(x: u8) -> u8;
}
"#;
    let inactive_emitted = emit_ok(
        &[Source { label: "inact.rs".into(), text: inactive_cfg_src.into(), module: Vec::new() }],
        &EmitChecksOptions { cases: 8, ..Default::default() },
    );
    assert!(
        !inactive_emitted.unchecked_clauses.iter().any(|u| u.clause_kind == "quantifier"),
        "non-`anneal` cfg_attr must not be scanned for quantifiers"
    );

    let bad_cp = emit_checks(
        &[Source { label: "inact.rs".into(), text: inactive_cfg_src.into(), module: Vec::new() }],
        &EmitChecksOptions { crate_path: "bad path!".into(), ..Default::default() },
    )
    .expect_err("invalid --crate-path must fail closed");
    assert!(bad_cp.iter().any(|e| e.diag.code == "E_ANNEAL_INVALID_OPTIONS"));

    let trailing_cp = emit_ok(
        &[Source { label: "inact.rs".into(), text: inactive_cfg_src.into(), module: Vec::new() }],
        &EmitChecksOptions { crate_path: "crate::".into(), ..Default::default() },
    );
    assert!(trailing_cp.wrappers_rs.contains("crate::active_only("));
    assert!(!trailing_cp.wrappers_rs.contains("crate::::active_only("));

    let super_cp = emit_ok(
        &[Source { label: "inact.rs".into(), text: inactive_cfg_src.into(), module: Vec::new() }],
        &EmitChecksOptions { crate_path: "super".into(), ..Default::default() },
    );
    assert!(super_cp.wrappers_rs.contains("super::super::active_only("));

    // 10. Quantifiers inside `if <a && b>` do not split mid-condition, and
    //     surrounding non-quantifier expressions in `||` / `+` still get full
    //     `crate::analyze` scope and type checks.
    let if_and_quant = r#"
#[cfg_attr(anneal, anneal::spec(
    ensures(|ret| if a && b { forall(|k: u8| k == k) } else { ret == x })
))]
pub fn if_cond_and_quant(a: bool, b: bool, x: u8) -> u8 { x }
"#;
    let if_emitted = emit_ok(
        &[Source { label: "ifq.rs".into(), text: if_and_quant.into(), module: Vec::new() }],
        &EmitChecksOptions { cases: 8, ..Default::default() },
    );
    assert!(if_emitted.unchecked_clauses.iter().any(|u| u.clause_kind == "quantifier"));

    let bad_ident_or_q = r#"
#[cfg_attr(anneal, anneal::spec(ensures(|ret| ret == unknown_var || forall(|k: u8| k == k))))]
pub fn bad_or_q(x: u8) -> u8 { x }
"#;
    let errs_or = emit_checks(
        &[Source { label: "bad_or.rs".into(), text: bad_ident_or_q.into(), module: Vec::new() }],
        &EmitChecksOptions::default(),
    )
    .expect_err("unknown ident next to `|| forall(...)` must fail");
    assert!(errs_or.iter().any(|e| e.diag.code == "E_ANNEAL_SPEC_UNKNOWN_IDENT"));

    let bad_ty_q = r#"
#[cfg_attr(anneal, anneal::spec(ensures(|ret| forall(|k: u8| k == k) + 1u8 == ret)))]
pub fn bad_ty(x: u8) -> u8 { x }
"#;
    let errs_ty = emit_checks(
        &[Source { label: "bad_ty.rs".into(), text: bad_ty_q.into(), module: Vec::new() }],
        &EmitChecksOptions::default(),
    )
    .expect_err("`forall(...) + 1u8` must fail type checking");
    assert!(errs_ty.iter().any(|e| {
        e.diag.code == "E_ANNEAL_SPEC_TYPE_MISMATCH"
            || e.diag.code == "E_ANNEAL_AMBIGUOUS_SPEC_ARITH"
    }));

    // 11. Balanced `<Ty as Trait>::f` qualification preserves compound self
    //     types and qualifies generic inner types + local `mod core` items.
    let qself_src = r#"
pub mod core {
    #[cfg_attr(anneal, anneal::spec(ensures(|ret| ret == x)))]
    pub fn local_f(x: u8) -> u8 { x }
}

anneal::external_spec! {
    #[spec(target = "<Wrapper<u8> as Tr>::f", ensures(|ret| ret == x))]
    fn generic_target(x: u8) -> u8;

    #[spec(target = "<[u8; 4] as Tr>::f", ensures(|ret| ret == x))]
    fn array_target(x: u8) -> u8;

    #[spec(target = "<(u8, u8) as Tr>::f", ensures(|ret| ret == x))]
    fn tuple_target(x: u8) -> u8;
}
"#;
    let qself_emitted = emit_ok(
        &[Source { label: "qs.rs".into(), text: qself_src.into(), module: Vec::new() }],
        &EmitChecksOptions::default(),
    );
    assert!(qself_emitted.wrappers_rs.contains("crate::core::local_f("));
    assert!(qself_emitted.wrappers_rs.contains("<crate::Wrapper<u8> as crate::Tr>::f("));
    assert!(qself_emitted.wrappers_rs.contains("<[u8; 4] as crate::Tr>::f("));
    assert!(qself_emitted.wrappers_rs.contains("<(u8, u8) as crate::Tr>::f("));

    // 12. CLI exits 2 on invalid `--crate-path` and on `--seed` under
    //     `--harness proptest`; proptest report emits `"seed": null`.
    let bin = env!("CARGO_BIN_EXE_anneal-spec-lower");
    let cli_src = tmp.path().join("cli_opt.rs");
    fs::write(&cli_src, inactive_cfg_src).unwrap();
    let bad_cp_cli = Command::new(bin)
        .args([
            "emit-checks",
            "--crate-path",
            "bad path!",
            "--out-dir",
            tmp.path().join("out_bad_cp").to_str().unwrap(),
            cli_src.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert_eq!(bad_cp_cli.status.code(), Some(2));

    let bad_seed_cli = Command::new(bin)
        .args([
            "emit-checks",
            "--harness",
            "proptest",
            "--seed",
            "123",
            "--out-dir",
            tmp.path().join("out_bad_seed").to_str().unwrap(),
            cli_src.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert_eq!(bad_seed_cli.status.code(), Some(2));

    let proptest_emitted = emit_ok(
        &[Source { label: "inact.rs".into(), text: inactive_cfg_src.into(), module: Vec::new() }],
        &EmitChecksOptions { harness: HarnessMode::Proptest, ..Default::default() },
    );
    let proptest_report: Value = serde_json::from_str(&proptest_emitted.report_json).unwrap();
    assert!(proptest_report["seed"].is_null());

    // 13. `let`, `match`, and `matches!` binders referenced only inside a
    //     stubbed quantifier are counted as used, while genuinely unused `let`
    //     binders still fail with `E_ANNEAL_UNUSED_LET`.
    let quant_binders_ok = r#"
#[cfg_attr(anneal, anneal::spec(
    ensures(|ret| {
        let m = x;
        forall(|k: u8| k <= m || k > m)
    }),
    ensures(|ret| match x {
        n @ 1u8..=10u8 => forall(|k: u8| k <= n || k > n),
        _ => ret == x,
    }),
    ensures(|ret| matches!(x, p @ 1u8..=10u8 if forall(|k: u8| k <= p || k > p)) || ret == x)
))]
pub fn binders_in_quant(x: u8) -> u8 { x }
"#;
    let qb_emitted = emit_ok(
        &[Source { label: "qb.rs".into(), text: quant_binders_ok.into(), module: Vec::new() }],
        &EmitChecksOptions { cases: 8, ..Default::default() },
    );
    assert_eq!(
        qb_emitted.unchecked_clauses.iter().filter(|u| u.clause_kind == "quantifier").count(),
        3
    );

    let quant_unused_let = r#"
#[cfg_attr(anneal, anneal::spec(ensures(|ret| {
    let m = x;
    let truly_unused = x;
    forall(|k: u8| k <= m || k > m)
})))]
pub fn unused_in_quant(x: u8) -> u8 { x }
"#;
    let errs_unused = emit_checks(
        &[Source { label: "ul.rs".into(), text: quant_unused_let.into(), module: Vec::new() }],
        &EmitChecksOptions::default(),
    )
    .expect_err("truly unused let binding must still fail E_ANNEAL_UNUSED_LET");
    assert!(errs_unused.iter().any(|e| e.diag.code == "E_ANNEAL_UNUSED_LET"));

    // 14. Nested `TypePath::qself` qualifies both self type and trait prefix.
    let nested_qself = r#"
anneal::external_spec! {
    #[spec(target = "<<Foo as Bar>::Assoc as Baz>::f", ensures(|ret| ret == x))]
    fn nested_assoc(x: u8) -> u8;
}
"#;
    let nq_emitted = emit_ok(
        &[Source { label: "nq.rs".into(), text: nested_qself.into(), module: Vec::new() }],
        &EmitChecksOptions::default(),
    );
    assert!(
        nq_emitted.wrappers_rs.contains("<<crate::Foo as crate::Bar>::Assoc as crate::Baz>::f("),
        "expected nested qself trait prefix qualified, got:\n{}",
        nq_emitted.wrappers_rs
    );
}
