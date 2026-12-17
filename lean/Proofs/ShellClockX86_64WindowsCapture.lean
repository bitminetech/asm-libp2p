import Proofs.ShellClockX86_64WindowsNative
namespace Libp2p.ShellClock.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem} {q : Samples}


theorem throughLink (e : Boundary r b s) (j : Nat) (fit : j+8 ≤ 56) (v : Word) :
    (m.writeSize .q (link s) v).readSize .q (entry s+word j) =
    m.readSize .q (entry s+word j) := by
  apply afterWrite
  intro p hp atLink
  obtain ⟨i,hi,eq⟩ := atLink
  exact e.stackFree _ ⟨i,by omega,eq⟩ (slice fit hp)


theorem capture0
    (mem : u.mem = (initial s).writeSize .q (link s) (resume b 0)) :
    Safe s u.mem := by
  rw [mem]
  exact (beginSafe s).call (resume b 0)

theorem capture1 (e : Boundary r b s) (safe : Safe s v.mem)
    (old8 : v.mem.readSize .q (entry s+8) = q.sec)
    (mem : u.mem = (v.mem).writeSize .q (link s) (resume b 1)) :
    Safe s u.mem ∧
    u.mem.readSize .q (entry s+8) = q.sec := by
  rw [mem]
  have st := (safe).call (resume b 1)
  refine ⟨by simpa [word] using st,?_⟩
  · apply Eq.trans (by simpa [word] using throughLink (m:=v.mem) e 8 (by decide) (resume b 1))
    exact old8

theorem keep1 (e : Boundary r b s) (h : Reply s u v q 1)
    (old8 : u.mem.readSize .q (entry s+8) = q.sec) :
    v.mem.readSize .q (entry s+8) = q.sec := by
  · have clear := preserved (k:=8) e h (by decide)
      (fun _ hp => disjoint (k:=16) (l:=8) (by decide) (by decide) (by decide) hp)
    simpa [word] using clear.trans (by simpa [word] using old8 : u.mem.readSize .q (entry s+word 8) = q.sec)

theorem capture2 (e : Boundary r b s) (safe : Safe s v.mem)
    (mem : u.mem = (((v.mem.writeSize .q (entry s+40) (windowsUs q.sec q.nano)).writeSize .q (entry s) ((windowsUs q.sec q.nano)/1000))).writeSize .q (link s) (resume b 2)) :
    Safe s u.mem ∧
    u.mem.readSize .q (entry s+40) = windowsUs q.sec q.nano ∧
    u.mem.readSize .q (entry s) = (windowsUs q.sec q.nano)/1000 := by
  rw [mem]
  have st := (((safe).write 40 (by decide) (windowsUs q.sec q.nano)).write 0 (by decide) ((windowsUs q.sec q.nano)/1000)).call (resume b 2)
  refine ⟨by simpa [word] using st,?_,?_⟩
  · apply Eq.trans (by simpa [word] using throughLink (m:=((v.mem.writeSize .q (entry s+40) (windowsUs q.sec q.nano)).writeSize .q (entry s) ((windowsUs q.sec q.nano)/1000))) e 40 (by decide) (resume b 2))
    have eq := other (m:=v.mem.writeSize .q (entry s+40) (windowsUs q.sec q.nano)) (p:=entry s)
      (v:=(windowsUs q.sec q.nano)/1000) 40 0 (by decide) (by decide) (by decide)
    simp [word] at eq
    exact eq.trans (readStored _ _ _)
  · apply Eq.trans (by simpa [word] using throughLink (m:=((v.mem.writeSize .q (entry s+40) (windowsUs q.sec q.nano)).writeSize .q (entry s) ((windowsUs q.sec q.nano)/1000))) e 0 (by decide) (resume b 2))
    exact readStored _ _ _

theorem keep2 (e : Boundary r b s) (h : Reply s u v q 2)
    (old40 : u.mem.readSize .q (entry s+40) = windowsUs q.sec q.nano)
    (old0 : u.mem.readSize .q (entry s) = (windowsUs q.sec q.nano)/1000) :
    v.mem.readSize .q (entry s+40) = windowsUs q.sec q.nano ∧
    v.mem.readSize .q (entry s) = (windowsUs q.sec q.nano)/1000 := by
  refine ⟨?_,?_⟩
  · have clear := preserved (k:=40) e h (by decide)
      (fun _ hp => disjoint (k:=8) (l:=8) (by decide) (by decide) (by decide) hp)
    simpa [word] using clear.trans (by simpa [word] using old40 : u.mem.readSize .q (entry s+word 40) = windowsUs q.sec q.nano)
  · have clear := preserved (k:=0) e h (by decide)
      (fun _ hp => disjoint (k:=8) (l:=8) (by decide) (by decide) (by decide) hp)
    simpa [word] using clear.trans (by simpa [word] using old0 : u.mem.readSize .q (entry s+word 0) = (windowsUs q.sec q.nano)/1000)

theorem capture3 (e : Boundary r b s) (safe : Safe s v.mem)
    (old40 : v.mem.readSize .q (entry s+40) = windowsUs q.sec q.nano)
    (old0 : v.mem.readSize .q (entry s) = (windowsUs q.sec q.nano)/1000)
    (mem : u.mem = ((v.mem.writeSize .q (entry s+48) (windowsUnix q.realtime))).writeSize .q (link s) (resume b 3)) :
    Safe s u.mem ∧
    u.mem.readSize .q (entry s+40) = windowsUs q.sec q.nano ∧
    u.mem.readSize .q (entry s) = (windowsUs q.sec q.nano)/1000 ∧
    u.mem.readSize .q (entry s+48) = windowsUnix q.realtime := by
  rw [mem]
  have st := ((safe).write 48 (by decide) (windowsUnix q.realtime)).call (resume b 3)
  refine ⟨by simpa [word] using st,?_,?_,?_⟩
  · apply Eq.trans (by simpa [word] using throughLink (m:=(v.mem.writeSize .q (entry s+48) (windowsUnix q.realtime))) e 40 (by decide) (resume b 3))
    exact (by simpa [word] using other (m:=v.mem) (p:=entry s) (v:=windowsUnix q.realtime) 40 48 (by decide) (by decide) (by decide) : _ = v.mem.readSize .q (entry s+40)).trans old40
  · apply Eq.trans (by simpa [word] using throughLink (m:=(v.mem.writeSize .q (entry s+48) (windowsUnix q.realtime))) e 0 (by decide) (resume b 3))
    exact (by simpa [word] using other (m:=v.mem) (p:=entry s) (v:=windowsUnix q.realtime) 0 48 (by decide) (by decide) (by decide) : _ = v.mem.readSize .q (entry s)).trans old0
  · apply Eq.trans (by simpa [word] using throughLink (m:=(v.mem.writeSize .q (entry s+48) (windowsUnix q.realtime))) e 48 (by decide) (resume b 3))
    exact readStored _ _ _

theorem keep3 (e : Boundary r b s) (h : Reply s u v q 3)
    (old40 : u.mem.readSize .q (entry s+40) = windowsUs q.sec q.nano)
    (old0 : u.mem.readSize .q (entry s) = (windowsUs q.sec q.nano)/1000)
    (old48 : u.mem.readSize .q (entry s+48) = windowsUnix q.realtime) :
    v.mem.readSize .q (entry s+40) = windowsUs q.sec q.nano ∧
    v.mem.readSize .q (entry s) = (windowsUs q.sec q.nano)/1000 ∧
    v.mem.readSize .q (entry s+48) = windowsUnix q.realtime := by
  refine ⟨?_,?_,?_⟩
  · have clear := preserved (k:=40) e h (by decide)
      (fun _ hp => disjoint (k:=8) (l:=32) (by decide) (by decide) (by decide) hp)
    simpa [word] using clear.trans (by simpa [word] using old40 : u.mem.readSize .q (entry s+word 40) = windowsUs q.sec q.nano)
  · have clear := preserved (k:=0) e h (by decide)
      (fun _ hp => disjoint (k:=8) (l:=32) (by decide) (by decide) (by decide) hp)
    simpa [word] using clear.trans (by simpa [word] using old0 : u.mem.readSize .q (entry s+word 0) = (windowsUs q.sec q.nano)/1000)
  · have clear := preserved (k:=48) e h (by decide)
      (fun _ hp => disjoint (k:=8) (l:=32) (by decide) (by decide) (by decide) hp)
    simpa [word] using clear.trans (by simpa [word] using old48 : u.mem.readSize .q (entry s+word 48) = windowsUnix q.realtime)

end Libp2p.ShellClock.X86_64.Windows
