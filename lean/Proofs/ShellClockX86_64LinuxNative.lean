import Models.ShellClockX86_64LinuxTrace
import Proofs.ShellClockX86_64LinuxMemory
namespace Libp2p.ShellClock.X86_64.Linux
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem} {q : Samples}

theorem execute {xs : List (Fin 36)} {es : List Observation} {post : Cpu → Prop}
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
  stk : u.regs.rsp = frame s
  inputs : args s u j
  back : u.regs.r9 = entry s

structure Back (b : Word) (s : Cpu) (j : Nat) (v : Cpu) : Prop where
  ip : v.rip = resume b j
  run : v.ms = none
  held : Kept s v
  stk : v.regs.rsp = frame s
  safe : Safe s v.mem
  ptr : v.regs.r9 = entry s

theorem ready {j : Nat} (e : Boundary r b s) (hj : j < 3)
    (d : Dispatch b s j u) (safe : Safe s u.mem) : Ready r b s u j := by
  obtain ⟨ip,alive,_,stk,inputs,back⟩ := d
  have st := safe.st
  have room : extent j ≠ 0 → r.write (destination s j) (extent j) := by
    intro nz
    apply e.writable
    have idx : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases idx with rfl | rfl | rfl <;> decide
  refine ⟨ip,alive,inputs,by rw [stk];exact e.stackAlignment,
    by rw [ip]; exact e.apiCode j hj,room,?_⟩
  refine ⟨loaded e st,?_⟩
  have idx : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases idx with rfl|rfl|rfl
  all_goals decide +kernel

theorem Reply.stable {j : Nat} (h : Reply s u v q j) : Stable (touched s j) u.mem v.mem :=
  h.outside

theorem completed {j : Nat} (hj : j < 3) (d : Dispatch b s j u)
    (safe : Safe s u.mem) (h : Reply s u v q j) : Back b s j v := by
  refine ⟨?_,h.live,combine d.held h.keep,?_,?_,h.pointer.trans d.back⟩
  · rw [h.next,d.ip]
    have idx : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases idx with rfl|rfl|rfl <;> simp [origin,resume,word,BitVec.add_assoc]
  · exact h.stack.trans d.stk
  · apply thenWrite safe
    apply widen h.stable
    intro x hit
    apply slice (p:=entry s) (n:=extent j) (k:=([8, 8, 8] : List Nat)[j]!) _ hit
    have idx : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases idx with rfl | rfl | rfl <;> decide

theorem preserved {j k : Nat} (_e : Boundary r b s) (h : Reply s u v q j)
    (_fit : k+8 ≤ 56) (clear : ∀ p, Region (entry s+word k) 8 p →
      ¬Region (destination s j) (extent j) p) :
    v.mem.readSize .q (entry s+word k) = u.mem.readSize .q (entry s+word k) := by
  exact fixed h.stable clear

end Libp2p.ShellClock.X86_64.Linux
