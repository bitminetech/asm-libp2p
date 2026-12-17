import Models.ShellClockARM64LinuxTrace
import Proofs.ShellClockARM64LinuxMemory
namespace Libp2p.ShellClock.ARM64.Linux
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory} {q : Samples}

theorem execute {xs : List (Fin 36)} {es : List Observation} {post : State → Prop}
    (h : Located b v xs ∧ trace b v xs = es ∧ post (roll b v xs)) :
    ∃ u, Single b v es u ∧ post u := by
  obtain ⟨l,tr,o⟩ := h
  subst es
  exact ⟨_,⟨l.run,fun _ g => segment_unique g l.run rfl⟩,o⟩


structure Dispatch (b : Word) (s : State) (j : Nat) (u : State) : Prop where
  ip : u.pc = origin b j
  run : u.status = .Running
  held : Retained s u
  stk : u.sp = frame s
  inputs : args s u j
  back : u.readReg64 .lr = s.readReg64 .lr ∧ u.readReg64 (.gpr 6) = entry s

structure Back (b : Word) (s : State) (j : Nat) (v : State) : Prop where
  ip : v.pc = resume b j
  run : v.status = .Running
  held : Retained s v
  stk : v.sp = frame s
  safe : Safe s v.mem
  ptr : v.readReg64 .lr = s.readReg64 .lr ∧ v.readReg64 (.gpr 6) = entry s

theorem ready {j : Nat} (e : Boundary b s) (hj : j < 3)
    (d : Dispatch b s j u) (safe : Safe s u.mem) : Ready b s u j := by
  obtain ⟨ip,alive,_,stk,inputs,back⟩ := d
  have st := safe.st
  have exec (p : Word) (n : Nat) (g : s.mem.canExec p n = true) : u.mem.canExec p n = true := by
    unfold Memory.canExec at *
    induction n generalizing p with
    | zero => exact g
    | succ n ih =>
      simp only [Memory.allPerm,Bool.and_eq_true,st.1] at g ⊢
      exact ⟨g.1,ih _ g.2⟩
  have room : extent j ≠ 0 → u.mem.canWrite (destination s j) (extent j) = true := by
    intro nz
    rw [st.2.2.1]
    apply e.writable
    have idx : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases idx with rfl | rfl | rfl <;> decide
  refine ⟨ip,alive,inputs,by rw [stk];exact e.stackAlignment,
    by rw [ip]; exact exec _ _ (e.apiCode j hj),room,?_⟩
  rw [ip]
  have idx : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases idx with rfl|rfl|rfl
  · exact fetch_instruction (loaded e st) ⟨4,by decide⟩
  · exact fetch_instruction (loaded e st) ⟨20,by decide⟩
  · exact fetch_instruction (loaded e st) ⟨28,by decide⟩

theorem Reply.stable {j : Nat} (h : Reply s u v q j) : Stable (touched s j) u.mem v.mem :=
  ⟨h.perms,h.readable,h.writable,h.outside⟩

theorem completed {j : Nat} (hj : j < 3) (d : Dispatch b s j u)
    (safe : Safe s u.mem) (h : Reply s u v q j) : Back b s j v := by
  refine ⟨?_,h.live,combine d.held h.keep,?_,?_,⟨h.link.trans d.back.1,h.pointer.trans d.back.2⟩⟩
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

theorem preserved {j k : Nat} (_e : Boundary b s) (h : Reply s u v q j)
    (_fit : k+8 ≤ 56) (clear : ∀ p, Contains (entry s+word k) 8 p →
      ¬Contains (destination s j) (extent j) p) :
    v.mem.read64 (entry s+word k) = u.mem.read64 (entry s+word k) := by
  exact fixed h.stable clear

end Libp2p.ShellClock.ARM64.Linux
