import Proofs.ShellClockARM64LinuxNative
namespace Libp2p.ShellClock.ARM64.Linux
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory} {q : Samples}


theorem capture0
    (mem : u.mem = initial s) :
    Safe s u.mem := by
  rw [mem]
  exact beginSafe s

theorem capture1 (safe : Safe s v.mem)
    (mem : u.mem = ((v.mem.write64 (entry s+40) (monotonic q.sec q.nano)).write64 (entry s) ((monotonic q.sec q.nano)/1000))) :
    Safe s u.mem ∧
    u.mem.read64 (entry s+40) = monotonic q.sec q.nano ∧
    u.mem.read64 (entry s) = (monotonic q.sec q.nano)/1000 := by
  rw [mem]
  have st := ((safe).write 40 (by decide) (monotonic q.sec q.nano)).write 0 (by decide) ((monotonic q.sec q.nano)/1000)
  refine ⟨by simpa [word] using st,?_,?_⟩
  · have eq := other (m:=v.mem.write64 (entry s+40) (monotonic q.sec q.nano)) (p:=entry s)
      (v:=(monotonic q.sec q.nano)/1000) 40 0 (by decide) (by decide) (by decide)
    simp [word] at eq
    exact eq.trans (readWordWrite _ _ _)
  · exact readWordWrite _ _ _

theorem keep1 (e : Boundary b s) (h : Reply s u v q 1)
    (old40 : u.mem.read64 (entry s+40) = monotonic q.sec q.nano)
    (old0 : u.mem.read64 (entry s) = (monotonic q.sec q.nano)/1000) :
    v.mem.read64 (entry s+40) = monotonic q.sec q.nano ∧
    v.mem.read64 (entry s) = (monotonic q.sec q.nano)/1000 := by
  refine ⟨?_,?_⟩
  · have clear := preserved (k:=40) e h (by decide)
      (fun _ hp => disjoint (k:=8) (l:=16) (by decide) (by decide) (by decide) hp)
    simpa [word] using clear.trans (by simpa [word] using old40 : u.mem.read64 (entry s+word 40) = monotonic q.sec q.nano)
  · have clear := preserved (k:=0) e h (by decide)
      (fun _ hp => disjoint (k:=8) (l:=16) (by decide) (by decide) (by decide) hp)
    simpa [word] using clear.trans (by simpa [word] using old0 : u.mem.read64 (entry s+word 0) = (monotonic q.sec q.nano)/1000)

theorem capture2 (safe : Safe s v.mem)
    (old40 : v.mem.read64 (entry s+40) = monotonic q.sec q.nano)
    (old0 : v.mem.read64 (entry s) = (monotonic q.sec q.nano)/1000)
    (mem : u.mem = (v.mem.write64 (entry s+48) (q.realtime))) :
    Safe s u.mem ∧
    u.mem.read64 (entry s+40) = monotonic q.sec q.nano ∧
    u.mem.read64 (entry s) = (monotonic q.sec q.nano)/1000 ∧
    u.mem.read64 (entry s+48) = q.realtime := by
  rw [mem]
  have st := (safe).write 48 (by decide) (q.realtime)
  refine ⟨by simpa [word] using st,?_,?_,?_⟩
  · exact (by simpa [word] using other (m:=v.mem) (p:=entry s) (v:=q.realtime) 40 48 (by decide) (by decide) (by decide) : _ = v.mem.read64 (entry s+40)).trans old40
  · exact (by simpa [word] using other (m:=v.mem) (p:=entry s) (v:=q.realtime) 0 48 (by decide) (by decide) (by decide) : _ = v.mem.read64 (entry s)).trans old0
  · exact readWordWrite _ _ _

theorem keep2 (e : Boundary b s) (h : Reply s u v q 2)
    (old40 : u.mem.read64 (entry s+40) = monotonic q.sec q.nano)
    (old0 : u.mem.read64 (entry s) = (monotonic q.sec q.nano)/1000)
    (old48 : u.mem.read64 (entry s+48) = q.realtime) :
    v.mem.read64 (entry s+40) = monotonic q.sec q.nano ∧
    v.mem.read64 (entry s) = (monotonic q.sec q.nano)/1000 ∧
    v.mem.read64 (entry s+48) = q.realtime := by
  refine ⟨?_,?_,?_⟩
  · have clear := preserved (k:=40) e h (by decide)
      (fun _ hp => disjoint (k:=8) (l:=32) (by decide) (by decide) (by decide) hp)
    simpa [word] using clear.trans (by simpa [word] using old40 : u.mem.read64 (entry s+word 40) = monotonic q.sec q.nano)
  · have clear := preserved (k:=0) e h (by decide)
      (fun _ hp => disjoint (k:=8) (l:=32) (by decide) (by decide) (by decide) hp)
    simpa [word] using clear.trans (by simpa [word] using old0 : u.mem.read64 (entry s+word 0) = (monotonic q.sec q.nano)/1000)
  · have clear := preserved (k:=48) e h (by decide)
      (fun _ hp => disjoint (k:=8) (l:=32) (by decide) (by decide) (by decide) hp)
    simpa [word] using clear.trans (by simpa [word] using old48 : u.mem.read64 (entry s+word 48) = q.realtime)

end Libp2p.ShellClock.ARM64.Linux
