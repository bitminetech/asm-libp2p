import Models.ShellClockX86_64WindowsTrace
import Proofs.ShellClockX86_64WindowsMemory
namespace Libp2p.ShellClock.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem} {q : Samples}

theorem execute {xs : List (Fin 43)} {es : List Observation} {post : Cpu → Prop}
    (e : Boundary r b s) (h : Located b v xs ∧ trace v xs = es ∧
      (∀ x ∈ es, permits r x) ∧ post (roll v xs)) :
    ∃ u, Single r b v es u ∧ post u := by
  obtain ⟨l,tr,ok,o⟩ := h
  subst es
  have g := l.run e.code ok
  exact ⟨_,⟨g,fun _ other => segment_unique other g rfl⟩,o⟩


structure Dispatch (b : Word) (s : Cpu) (j : Nat) (u : Cpu) : Prop where
  ip : u.rip = origin b j
  run : u.ms = none
  held : Kept s u
  stk : u.regs.rsp = link s
  inputs : args s u j
  back : ret u = resume b j

structure Back (b : Word) (s : Cpu) (j : Nat) (v : Cpu) : Prop where
  ip : v.rip = resume b j
  run : v.ms = none
  held : Kept s v
  stk : v.regs.rsp = frame s
  safe : Safe s v.mem
  ptr : True

theorem ready {j : Nat} (e : Boundary r b s) (hj : j < 4)
    (d : Dispatch b s j u) (safe : Safe s u.mem) : Ready r b s u j := by
  obtain ⟨ip,alive,_,stk,inputs,back⟩ := d
  have st := safe.st
  have lo := e.stackExtent
  have al := e.stackAlignment
  have hi := e.retSlot
  have pos : (link s).toNat = s.regs.rsp.toNat - 48 := by
    have h : link s = s.regs.rsp - 48 := by simp [link,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rw [h,BitVec.toNat_sub_of_le (by rw [BitVec.le_def];exact lo)]
    rfl
  have room : extent j ≠ 0 → r.write (destination s j) (extent j) := by
    intro nz
    apply e.writable
    have idx : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases idx with rfl | rfl | rfl | rfl <;> decide
  refine ⟨ip,alive,inputs,by rw [stk,pos];omega,
    by rw [ip]; exact e.apiCode j hj,room,back,by rw [stk];exact e.linkR,by rw [stk,pos];omega,?_⟩
  rw [stk,show link s+8 = frame s by simp [link,BitVec.sub_eq_add_neg,BitVec.add_assoc]]
  exact e.shadow.1


theorem Reply.stable {j : Nat} (h : Reply s u v q j) : Stable (touched s j) u.mem v.mem :=
  h.outside

theorem completed {j : Nat} (hj : j < 4) (d : Dispatch b s j u)
    (safe : Safe s u.mem) (h : Reply s u v q j) : Back b s j v := by
  refine ⟨?_,h.live,combine d.held h.keep,?_,?_,trivial⟩
  · exact h.next.trans d.back
  · rw [h.stack,d.stk];simp [link,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · apply thenWrite safe
    apply widen h.stable
    intro x hit
    rcases hit with hit|home
    case inr =>
      right
      apply slice (k:=8) (n:=32) (by decide)
      simpa [link,word,BitVec.sub_eq_add_neg,BitVec.add_assoc] using home
    left
    apply slice (p:=entry s) (n:=extent j) (k:=([8, 16, 8, 8] : List Nat)[j]!) _ hit
    have idx : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases idx with rfl | rfl | rfl | rfl <;> decide

theorem preserved {j k : Nat} (e : Boundary r b s) (h : Reply s u v q j)
    (fit : k+8 ≤ 56) (clear : ∀ p, Region (entry s+word k) 8 p →
      ¬Region (destination s j) (extent j) p) :
    v.mem.readSize .q (entry s+word k) = u.mem.readSize .q (entry s+word k) := by
  apply fixed h.stable
  intro p hp
  rintro (hit|home)
  · exact clear _ hp hit
  · apply e.stackFree p _ (slice fit hp)
    apply slice (k:=8) (n:=32) (by decide)
    simpa [link,word,BitVec.sub_eq_add_neg,BitVec.add_assoc] using home

end Libp2p.ShellClock.X86_64.Windows
