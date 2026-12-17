import Proofs.ShellClockX86_64LinuxNative
namespace Libp2p.ShellClock.X86_64.Linux
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem} {q : Samples}


theorem capture0
    (mem : u.mem = initial s) :
    Safe s u.mem := by
  rw [mem]
  exact beginSafe s

theorem capture1 (safe : Safe s v.mem)
    (mem : u.mem = ((v.mem.writeSize .q (entry s+40) (monotonic q.sec q.nano)).writeSize .q (entry s) ((monotonic q.sec q.nano)/1000))) :
    Safe s u.mem ∧
    u.mem.readSize .q (entry s+40) = monotonic q.sec q.nano ∧
    u.mem.readSize .q (entry s) = (monotonic q.sec q.nano)/1000 := by
  rw [mem]
  have st := ((safe).write 40 (by decide) (monotonic q.sec q.nano)).write 0 (by decide) ((monotonic q.sec q.nano)/1000)
  refine ⟨by simpa [word] using st,?_,?_⟩
  · have eq := other (m:=v.mem.writeSize .q (entry s+40) (monotonic q.sec q.nano)) (p:=entry s)
      (v:=(monotonic q.sec q.nano)/1000) 40 0 (by decide) (by decide) (by decide)
    simp [word] at eq
    exact eq.trans (readStored _ _ _)
  · exact readStored _ _ _

theorem keep1 (e : Boundary r b s) (h : Reply s u v q 1)
    (old40 : u.mem.readSize .q (entry s+40) = monotonic q.sec q.nano)
    (old0 : u.mem.readSize .q (entry s) = (monotonic q.sec q.nano)/1000) :
    v.mem.readSize .q (entry s+40) = monotonic q.sec q.nano ∧
    v.mem.readSize .q (entry s) = (monotonic q.sec q.nano)/1000 := by
  refine ⟨?_,?_⟩
  · have clear := preserved (k:=40) e h (by decide)
      (fun _ hp => disjoint (k:=8) (l:=16) (by decide) (by decide) (by decide) hp)
    simpa [word] using clear.trans (by simpa [word] using old40 : u.mem.readSize .q (entry s+word 40) = monotonic q.sec q.nano)
  · have clear := preserved (k:=0) e h (by decide)
      (fun _ hp => disjoint (k:=8) (l:=16) (by decide) (by decide) (by decide) hp)
    simpa [word] using clear.trans (by simpa [word] using old0 : u.mem.readSize .q (entry s+word 0) = (monotonic q.sec q.nano)/1000)

theorem capture2 (safe : Safe s v.mem)
    (old40 : v.mem.readSize .q (entry s+40) = monotonic q.sec q.nano)
    (old0 : v.mem.readSize .q (entry s) = (monotonic q.sec q.nano)/1000)
    (mem : u.mem = (v.mem.writeSize .q (entry s+48) (q.realtime))) :
    Safe s u.mem ∧
    u.mem.readSize .q (entry s+40) = monotonic q.sec q.nano ∧
    u.mem.readSize .q (entry s) = (monotonic q.sec q.nano)/1000 ∧
    u.mem.readSize .q (entry s+48) = q.realtime := by
  rw [mem]
  have st := (safe).write 48 (by decide) (q.realtime)
  refine ⟨by simpa [word] using st,?_,?_,?_⟩
  · exact (by simpa [word] using other (m:=v.mem) (p:=entry s) (v:=q.realtime) 40 48 (by decide) (by decide) (by decide) : _ = v.mem.readSize .q (entry s+40)).trans old40
  · exact (by simpa [word] using other (m:=v.mem) (p:=entry s) (v:=q.realtime) 0 48 (by decide) (by decide) (by decide) : _ = v.mem.readSize .q (entry s)).trans old0
  · exact readStored _ _ _

theorem keep2 (e : Boundary r b s) (h : Reply s u v q 2)
    (old40 : u.mem.readSize .q (entry s+40) = monotonic q.sec q.nano)
    (old0 : u.mem.readSize .q (entry s) = (monotonic q.sec q.nano)/1000)
    (old48 : u.mem.readSize .q (entry s+48) = q.realtime) :
    v.mem.readSize .q (entry s+40) = monotonic q.sec q.nano ∧
    v.mem.readSize .q (entry s) = (monotonic q.sec q.nano)/1000 ∧
    v.mem.readSize .q (entry s+48) = q.realtime := by
  refine ⟨?_,?_,?_⟩
  · have clear := preserved (k:=40) e h (by decide)
      (fun _ hp => disjoint (k:=8) (l:=32) (by decide) (by decide) (by decide) hp)
    simpa [word] using clear.trans (by simpa [word] using old40 : u.mem.readSize .q (entry s+word 40) = monotonic q.sec q.nano)
  · have clear := preserved (k:=0) e h (by decide)
      (fun _ hp => disjoint (k:=8) (l:=32) (by decide) (by decide) (by decide) hp)
    simpa [word] using clear.trans (by simpa [word] using old0 : u.mem.readSize .q (entry s+word 0) = (monotonic q.sec q.nano)/1000)
  · have clear := preserved (k:=48) e h (by decide)
      (fun _ hp => disjoint (k:=8) (l:=32) (by decide) (by decide) (by decide) hp)
    simpa [word] using clear.trans (by simpa [word] using old48 : u.mem.readSize .q (entry s+word 48) = q.realtime)

end Libp2p.ShellClock.X86_64.Linux
