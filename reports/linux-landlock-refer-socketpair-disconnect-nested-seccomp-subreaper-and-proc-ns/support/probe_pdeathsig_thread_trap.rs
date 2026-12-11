use std::os::unix::process::{CommandExt, ExitStatusExt};
use std::process::Command;
use std::sync::mpsc;
use std::thread;
use std::time::Duration;

const PR_SET_PDEATHSIG: i32 = 1;
const SIGKILL: i32 = 9;

unsafe extern "C" {
    fn prctl(option: i32, arg2: usize, arg3: usize, arg4: usize, arg5: usize) -> i32;
}

fn spawn_with_pdeathsig() -> std::process::Child {
    let mut cmd = Command::new("/bin/sleep");
    cmd.arg("0.3");
    unsafe {
        cmd.pre_exec(|| {
            if prctl(PR_SET_PDEATHSIG, SIGKILL as usize, 0, 0, 0) != 0 {
                return Err(std::io::Error::last_os_error());
            }
            Ok(())
        });
    }
    cmd.spawn().expect("spawn sleep failed")
}

fn main() {
    // Case 1: Worker thread spawns child with PR_SET_PDEATHSIG(SIGKILL) and immediately returns!
    // Parent process (main thread) remains alive and waits on the returned Child handle.
    let (tx, rx) = mpsc::channel();
    let worker = thread::spawn(move || {
        let child = spawn_with_pdeathsig();
        tx.send(child).unwrap();
        // Worker thread exits here while parent process is still alive!
    });
    let mut child_from_exiting_worker = rx.recv().unwrap();
    worker.join().unwrap();
    let st1 = child_from_exiting_worker.wait().unwrap();
    println!(
        "CASE_1_WORKER_THREAD_EXITS: success={} code={:?} signal={:?} (killed_by_pdeathsig={})",
        st1.success(),
        st1.code(),
        st1.signal(),
        st1.signal() == Some(SIGKILL)
    );

    // Case 2 (control): Spawning thread stays alive until child finishes.
    let (tx2, rx2) = mpsc::channel();
    let (done_tx, done_rx) = mpsc::channel();
    let persistent_worker = thread::spawn(move || {
        let child = spawn_with_pdeathsig();
        tx2.send(child).unwrap();
        let _ = done_rx.recv(); // Stay alive while child runs
    });
    let mut child_from_live_worker = rx2.recv().unwrap();
    let st2 = child_from_live_worker.wait().unwrap();
    let _ = done_tx.send(());
    persistent_worker.join().unwrap();
    println!(
        "CASE_2_PERSISTENT_THREAD:   success={} code={:?} signal={:?} (killed_by_pdeathsig={})",
        st2.success(),
        st2.code(),
        st2.signal(),
        st2.signal() == Some(SIGKILL)
    );

    // Prevent unused import warning
    let _ = Duration::from_millis(1);
}
