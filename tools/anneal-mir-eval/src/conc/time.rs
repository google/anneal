// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Countable dense modification-order timestamps, mirroring
//! `Trusted.Concurrency.{PosDyadic, DenseTime}`.
//!
//! A `PosDyadic` is a path in an infinite binary tree read in order
//! (`left p < mid < right p`), so any two distinct timestamps have a third
//! strictly between them. Equality is structural, which is what
//! `PosDyadic.beq` and `DenseTime.beq` compute.

use alloc::boxed::Box;

use serde::{Deserialize, Serialize};

/// Positive dyadic timestamp (`Trusted.Concurrency.PosDyadic`).
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum PosDyadic {
    Mid,
    Left(Box<PosDyadic>),
    Right(Box<PosDyadic>),
}

impl PosDyadic {
    /// `PosDyadic.left p`.
    pub fn left(p: PosDyadic) -> Self {
        Self::Left(Box::new(p))
    }

    /// `PosDyadic.right p`.
    pub fn right(p: PosDyadic) -> Self {
        Self::Right(Box::new(p))
    }

    /// `PosDyadic.lt`: the in-order traversal order of the tree.
    pub fn lt(&self, other: &Self) -> bool {
        let (mut a, mut b) = (self, other);
        loop {
            match (a, b) {
                (Self::Left(x), Self::Left(y)) | (Self::Right(x), Self::Right(y)) => {
                    a = x;
                    b = y;
                }
                (Self::Left(_), Self::Mid)
                | (Self::Left(_), Self::Right(_))
                | (Self::Mid, Self::Right(_)) => return true,
                _ => return false,
            }
        }
    }

    /// `PosDyadic.between`: a witness strictly between `self` and `other`
    /// whenever `self.lt(other)`, and `Mid` otherwise.
    pub fn between(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::Left(a), Self::Left(b)) => Self::left(a.between(b)),
            (Self::Left(a), Self::Mid) => Self::left(Self::right((**a).clone())),
            (Self::Left(_), Self::Right(_)) => Self::Mid,
            (Self::Mid, Self::Right(b)) => Self::right(Self::left((**b).clone())),
            (Self::Right(a), Self::Right(b)) => Self::right(a.between(b)),
            _ => Self::Mid,
        }
    }
}

/// Modification-order timestamp with least element `Bot`
/// (`Trusted.Concurrency.DenseTime`).
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum DenseTime {
    Bot,
    Pos(PosDyadic),
}

impl DenseTime {
    /// `DenseTime.lt`.
    pub fn lt(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Bot, Self::Pos(_)) => true,
            (Self::Pos(a), Self::Pos(b)) => a.lt(b),
            _ => false,
        }
    }

    /// `DenseTime.le` (`lt || beq`).
    pub fn le(&self, other: &Self) -> bool {
        self.lt(other) || self == other
    }

    /// `DenseTime.max` (`if lt a b then b else a`).
    pub fn max(&self, other: &Self) -> Self {
        if self.lt(other) { other.clone() } else { self.clone() }
    }

    /// `DenseTime.stepRight`: a strict right successor.
    pub fn step_right(&self) -> Self {
        match self {
            Self::Bot => Self::Pos(PosDyadic::Mid),
            Self::Pos(p) => Self::Pos(PosDyadic::right(p.clone())),
        }
    }

    /// `DenseTime.between`: a witness strictly between `self` and `other`
    /// whenever `self.lt(other)`, and `Bot` otherwise.
    pub fn between(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::Bot, Self::Pos(b)) => Self::Pos(PosDyadic::left(b.clone())),
            (Self::Pos(a), Self::Pos(b)) => Self::Pos(a.between(b)),
            _ => Self::Bot,
        }
    }

    /// Parse the compact path notation used in replay traces: `"bot"`, or a
    /// string of `L`/`R` steps from the root followed by `M` (so `"M"` is
    /// `.pos .mid` and `"RLM"` is `.pos (.right (.left .mid))`).
    pub fn parse_path(s: &str) -> Option<Self> {
        if s == "bot" {
            return Some(Self::Bot);
        }
        let steps = s.strip_suffix('M')?;
        let mut p = PosDyadic::Mid;
        for c in steps.chars().rev() {
            p = match c {
                'L' => PosDyadic::left(p),
                'R' => PosDyadic::right(p),
                _ => return None,
            };
        }
        Some(Self::Pos(p))
    }

    /// Render in the notation accepted by [`Self::parse_path`].
    pub fn to_path(&self) -> alloc::string::String {
        let mut out = alloc::string::String::new();
        let Self::Pos(root) = self else {
            out.push_str("bot");
            return out;
        };
        let mut p: &PosDyadic = root;
        loop {
            match p {
                PosDyadic::Mid => {
                    out.push('M');
                    return out;
                }
                PosDyadic::Left(next) => {
                    out.push('L');
                    p = next.as_ref();
                }
                PosDyadic::Right(next) => {
                    out.push('R');
                    p = next.as_ref();
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use alloc::vec::Vec;

    use super::*;

    fn t(s: &str) -> DenseTime {
        DenseTime::parse_path(s).unwrap()
    }

    #[test]
    fn path_round_trip() {
        for s in ["bot", "M", "LM", "RM", "RLM", "LLRRM"] {
            assert_eq!(t(s).to_path(), s);
        }
        assert_eq!(DenseTime::parse_path(""), None);
        assert_eq!(DenseTime::parse_path("RX M"), None);
        assert_eq!(t("RLM"), DenseTime::Pos(PosDyadic::right(PosDyadic::left(PosDyadic::Mid))));
    }

    #[test]
    fn order_is_in_order_traversal() {
        // In-order listing of the depth-3 tree plus `bot`.
        let sorted = ["bot", "LLM", "LM", "LRM", "M", "RLM", "RM", "RRM"];
        let ts: Vec<DenseTime> = sorted.iter().map(|s| t(s)).collect();
        for (i, a) in ts.iter().enumerate() {
            for (j, b) in ts.iter().enumerate() {
                assert_eq!(a.lt(b), i < j, "{} < {}", sorted[i], sorted[j]);
                assert_eq!(a.le(b), i <= j);
            }
        }
    }

    #[test]
    fn between_and_step_right_are_strict() {
        let ts: Vec<DenseTime> =
            ["bot", "LLM", "LM", "LRM", "M", "RLM", "RM", "RRM"].iter().map(|s| t(s)).collect();
        for a in &ts {
            assert!(a.lt(&a.step_right()));
            for b in &ts {
                if a.lt(b) {
                    let m = a.between(b);
                    assert!(a.lt(&m) && m.lt(b), "{a:?} {m:?} {b:?}");
                }
            }
        }
        assert_eq!(t("M").between(&t("bot")), DenseTime::Bot);
    }
}
