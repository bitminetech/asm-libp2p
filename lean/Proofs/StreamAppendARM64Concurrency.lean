import Proofs.StreamAppendARM64Steps
import Proofs.VarintLengthARM64Concurrency
import Proofs.MplexHeaderARM64

namespace Libp2p.StreamAppend.ARM64

open Arm64
open WantsPartial.ARM64 (Addr Access)
open MplexHeader (Span subspan)
open MplexHeader.ARM64.Memory (Agree)
open VarintLength.ARM64 (patchState applyStateWrites applyStateWrites_append
  read64_patch canRead_patch write64_commute_patch write8_allPerm)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

def PeerSafe (event : Access) (address : Addr) : Prop :=
  ¬ Span event.1 4 address ∧
    ∀ p n w, (p, n, w) ∈ event.2 → ¬ Span p n address

private theorem fetch_patch {base : Addr} {s : State} {a : Addr} {b : BitVec 8}
    (away : ¬ Span s.pc 4 a) :
    (program base).fetchMem (patchState s a b).mem (patchState s a b).pc =
      (program base).fetchMem s.mem s.pc := by
  have agree : Agree (patchState s a b).mem s.mem s.pc 4 := by
    intro q member
    have distinct : q ≠ a := fun eq => away (eq ▸ member)
    simp [patchState, State.setMem, Memory.write8, distinct]
  change (program base).fetchMem (patchState s a b).mem s.pc = _
  unfold Program.fetchMem
  rw [agree.canExec, agree.read32]

private theorem observed_patch (s : State) (a : Addr) (b : BitVec 8) (inst : Instr) :
    observed (patchState s a b) inst = observed s inst := by
  cases inst <;> try rfl
  all_goals split <;> rfl

private theorem observed_pc (s : State) (inst : Instr) : (observed s inst).1 = s.pc := rfl

private theorem word_read (s : State) (p a : Addr) (b : BitVec 8)
    (away : ¬ Span p 8 a) (grant : s.mem.canRead p 8 = true) :
    (patchState s a b).mem.canRead p 8 = true :=
  (canRead_patch _ _ _ _ (fun i eq => away ⟨i.val, i.isLt, eq.symm⟩)).trans grant

private theorem word_write (s : State) (p a : Addr) (b : BitVec 8)
    (grant : s.mem.canWrite p 8 = true) : (patchState s a b).mem.canWrite p 8 = true :=
  (write8_allPerm _ _ _ _ _ _).trans grant

private theorem grants_patch (s : State) (a : Addr) (b : BitVec 8) (inst : Instr)
    (grant : granted s inst) (safe : PeerSafe (observed s inst) a)
    (widths : ∀ p n w, (p, n, w) ∈ (observed s inst).2 → n = 8) :
    granted (patchState s a b) inst := by
  constructor
  · intro p n w member
    change (p,n,w) ∈ (observed (patchState s a b) inst).2 at member
    rw [observed_patch] at member
    have width := widths p n w member
    subst n
    have allowed := grant.1 p 8 w member
    cases w
    · exact word_read s p a b (safe.2 p 8 false member) allowed
    · exact word_write s p a b allowed
  · cases inst <;> try exact grant.2
    all_goals split <;> exact grant.2



private theorem accessWidth (s : State) (j : Fin 18) :
    ∀ p n w, (p, n, w) ∈ (observed s instructions[j.val]!).2 → n = 8 := by
  have sites : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 := by omega
  rcases sites with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals intro p n w member
  all_goals first
    | exact (List.not_mem_nil member).elim
    | have h := List.mem_singleton.mp member
      exact congrArg (fun o : Addr × Nat × Bool => o.2.1) h


private theorem patchLoad (s : State) (a : Addr) (b : BitVec 8) (dst : Reg) (p : Word)
    (far : ¬ Span p 8 a) :
    put (patchState s a b) dst ((s.mem.write8 a b).read64 p) =
      patchState (put s dst (s.mem.read64 p)) a b := by
  rw [read64_patch _ _ _ _ (fun j eq => far ⟨j.val, j.isLt, eq.symm⟩)]
  cases dst <;> rfl

private theorem patchStore (s : State) (a : Addr) (b : BitVec 8) (p v : Word)
    (far : ¬ Span p 8 a) :
    store (patchState s a b) p v = patchState (store s p v) a b := by
  change (s.setMem ((s.mem.write8 a b).write64 p v)).advancePC =
    (s.setMem ((s.mem.write64 p v).write8 a b)).advancePC
  rw [write64_commute_patch _ _ _ _ _ (fun j eq => far ⟨j.val, j.isLt, eq⟩)]

private theorem effectPatch (s : State) (j : Fin 18) (a : Addr) (b : BitVec 8)
    (safe : PeerSafe (observed s instructions[j.val]!) a) :
    effect j (patchState s a b) = patchState (effect j s) a b := by
  have sites : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 := by omega
  rcases sites with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact patchLoad s a b x2 _ (safe.2 _ 8 false List.mem_cons_self)
  · exact patchLoad s a b x1 _ (safe.2 _ 8 false List.mem_cons_self)
  · rfl
  · rfl
  · exact patchLoad s a b x3 _ (safe.2 _ 8 false List.mem_cons_self)
  · exact patchLoad s a b x6 _ (safe.2 _ 8 false List.mem_cons_self)
  · exact patchLoad s a b x4 _ (safe.2 _ 8 false List.mem_cons_self)
  · rfl
  · change (if !s.pstate.z then (patchState s a b).setPC (s.pc + 12) else
      (patchState s a b).advancePC) = patchState (if !s.pstate.z then s.setPC (s.pc + 12) else s.advancePC) a b
    split <;> rfl
  · exact patchStore s a b _ _ (safe.2 _ 8 true List.mem_cons_self)
  · rfl
  · rfl
  · exact patchStore s a b _ _ (safe.2 _ 8 true List.mem_cons_self)
  · exact patchStore s a b _ _ (safe.2 _ 8 true List.mem_cons_self)
  · rfl
  · exact patchStore s a b _ _ (safe.2 _ 8 true List.mem_cons_self)
  · rfl
  · rfl

theorem Retired.patch {base : Addr} {s t : State} {event : Access}
    (edge : Retired base s t event) (a : Addr) (b : BitVec 8)
    (safe : PeerSafe event a) : Retired base (patchState s a b) (patchState t a b) event := by
  cases edge with
  | step j live atSite fetch grant =>
    have valid := grants_patch s a b _ grant safe (accessWidth s j)
    have fetched := (fetch_patch (base := base) (s := s) (a := a) (b := b) safe.1).trans fetch
    have next := Retired.step (s := patchState s a b) j live atSite fetched valid
    rw [observed_patch, instruction_effect base j _ valid, effectPatch s j a b safe,
      ← instruction_effect base j _ grant] at next
    exact next

theorem Retires.patch {base : BitVec 64} {s t : State} {events : List Access}
    (run : Retires base events s t) (a : BitVec 64) (b : BitVec 8)
    (safe : ∀ e ∈ events, PeerSafe e a) :
    Retires base events (patchState s a b) (patchState t a b) := by
  induction run with
  | done => exact .done _
  | next edge _ ih =>
    exact .next (edge.patch a b (safe _ List.mem_cons_self))
      (ih (fun e mem => safe e (List.mem_cons_of_mem _ mem)))

theorem Retires.patches {base : BitVec 64} {s t : State} {events : List Access}
    (run : Retires base events s t) (writes : List PeerWrite)
    (safe : ∀ w ∈ writes, ∀ e ∈ events, PeerSafe e w.1) :
    Retires base events (applyStateWrites s writes) (applyStateWrites t writes) := by
  induction writes generalizing s t with
  | nil => exact run
  | cons w rest ih =>
    exact ih (run.patch w.1 w.2 (safe w List.mem_cons_self))
      (fun k mem => safe k (List.mem_cons_of_mem _ mem))

theorem Retires.schedule {base : BitVec 64} {s t : State} {events : List Access}
    (run : Retires base events s t) (slots : List (List PeerWrite))
    (length : slots.length = events.length + 1)
    (allowed : ∀ w ∈ slots.flatten, ∀ e ∈ events, PeerSafe e w.1) :
    Interleaves base events slots s (applyStateWrites t slots.flatten) := by
  induction events generalizing s t slots with
  | nil =>
    cases run
    cases slots with
    | nil => simp at length
    | cons trailing rest =>
      have empty : rest = [] := List.length_eq_zero_iff.mp (by simpa using length)
      subst rest
      simpa using Interleaves.done (base := base) _ trailing
  | cons e tail ih =>
    cases slots with
    | nil => simp at length
    | cons first rest =>
      have batch : ∀ w ∈ first, ∀ e' ∈ e :: tail, PeerSafe e' w.1 :=
        fun w hw e' hs => allowed w (by simp [hw]) e' hs
      have patches := run.patches first batch
      cases patches with
      | next step remaining =>
        rw [List.flatten_cons, applyStateWrites_append]
        exact .cpu step (ih remaining rest (by simpa using length) (fun w hw e' hs =>
          allowed w (by simp [hw]) e' (List.mem_cons_of_mem _ hs)))

end Libp2p.StreamAppend.ARM64
