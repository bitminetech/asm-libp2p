import Proofs.ShellListenARM64WindowsLeave
namespace Libp2p.ShellListen.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


variable {q : Request}

def Protected (s : State) (x : Word) :=
  ∃ j : Nat, 0 ≤ j ∧ j+8 ≤ 64 ∧ Contains (frame s+word j) 8 x

def Workspace (s : State) (x : Word) := stack s x ∧ ¬Protected s x

theorem saved.keep {P : Word → Prop} (h : saved s m) (st : Stable P m n)
    (sep : ∀ x, P x → ¬Protected s x) : saved s n := by
  have field (j : Nat) (lo : 0 ≤ j) (hi : j+8 ≤ 64) :
      n.read64 (frame s+word j) = m.read64 (frame s+word j) :=
    fixed st (fun x hit w => sep x w ⟨j,lo,hi,hit⟩)
  unfold saved
  rw [field 0 (by decide) (by decide),
      field 8 (by decide) (by decide),
      field 16 (by decide) (by decide),
      field 24 (by decide) (by decide),
      field 32 (by decide) (by decide),
      field 40 (by decide) (by decide),
      field 48 (by decide) (by decide),
      field 56 (by decide) (by decide)]
  exact h

theorem protectSlot (s : State) (j : Nat) (hi : j+8 ≤ 208) :
    ∀ x, Contains (frame s+word j) 8 x → stack s x :=
  stackSlot s j hi

theorem spaceSlot (s : State) (j : Nat) (lo : 64 ≤ j) (hi : j+8 ≤ 208) :
    ∀ x, Contains (frame s+word j) 8 x → Workspace s x := by
  intro x hit
  refine ⟨stackSlot s j (by omega) x hit,?_⟩
  rintro ⟨k,left,right,inside⟩
  exact apart (by omega : j+8 ≤ 320) (by omega : k+8 ≤ 320) (by omega) hit inside

theorem Good.temp {old : Memory} (h : Good s q old m) (st : Stable (Workspace s) m n) :
    Good s q old n :=
  ⟨thenWrite h.stable (widen st (fun _ hit => .inl hit.1)),
    fun x away => (st.2.2.2 x (fun hit => away hit.1)).trans (h.same x away),
    h.save.keep st (fun _ hit => hit.2)⟩

theorem tempOnly (st : Stable (Workspace s) m n) : Stable (stack s) m n :=
  widen st (fun _ hit => hit.1)

variable {old : Memory} {p : Request}

theorem saved.output (e : Boundary b s q) (h : saved s m)
    (st : Stable (output s q) m n) : saved s n := by
  apply h.keep st
  rintro x hit ⟨j,lo,hi,inside⟩
  exact e.stackFree _ (protectSlot s j (by omega) x inside) hit

theorem localGood (stable : Stable (stack s) s.mem m) (save : saved s m) : Good s q s.mem m :=
  ⟨localOnly stable,stable.2.2.2,save⟩

theorem Good.change (e : Boundary b s q) (h : Good s q old m) (p v : Word)
    (inside : ∀ x, Contains p 8 x → output s q x) :
    Good s q (store old p v) (store m p v) := by
  have changed : Stable (output s q) m (store m p v) := by
    unfold store
    exact (reflStable (output s q) m).word (v:=v) inside
  exact ⟨thenWrite h.stable (widen changed (fun _ hit => .inr (.inl hit))),h.same.word,h.save.output e changed⟩

theorem Good.recordWord (e : Boundary b s q) (h : Good s q old m)
    (i : Nat) (hi : i+8 ≤ 40) (v : Word) :
    Good s q (store old (result s+word i) v) (store m (result s+word i) v) :=
  Good.change e h _ _ (fun _ hit => slice hi hit)


def cursor (s : State) (_q : Request) (v : State) :=
  v.readReg64 (.gpr 19) = context s ∧ v.readReg64 (.gpr 20) = input s ∧
  v.readReg64 (.gpr 21) = result s

def Working (s : State) (q : Request) (x : Word) :=
  Workspace s x ∨ extra s q x ∨ output s q x

theorem Working.inside {x : Word} (h : Working s q x) : owned s q x :=
  h.elim (fun w => .inl w.1) (fun r => r.elim (fun e => .inr (.inr (.inr e))) (fun o => .inr (.inl o)))

theorem Working.unused (e : Boundary b s q) {x : Word} (h : Working s q x) : ¬Protected s x := by
  rintro ⟨j,lo,hi,hit⟩
  rcases h with wk | native | out
  · exact wk.2 ⟨j,lo,hi,hit⟩
  · exact e.saveFree x native (slice (by omega : j+8 ≤ 208) hit)
  · exact e.stackFree x (protectSlot s j (by omega) x hit) out

theorem Working.free (e : Boundary b s q) {x : Word} (h : Working s q x) : ¬pending s x :=
  e.distinct _ (h.elim (fun wk => .inl wk.1) (fun r => .inr r.symm))

theorem prepareFrame (e : Boundary b s q) (st : Stable (Working s q) (initial s) m) :
    Good s q m m ∧ m.read64 (context s+32) = word q.count := by
  have loc : Stable (stack s) s.mem (initial s) := spillOk8
  have stable := thenWrite (localOnly loc) (widen st (fun _ hit => hit.inside))
  have save := (saveOK s).keep st (fun _ hit => Working.unused e hit)
  refine ⟨⟨stable,fun _ _ => rfl,save⟩,?_⟩
  have same := thenWrite (widen loc (Q:=fun x => ¬pending s x) (fun x hit => e.distinct x (.inl hit)))
    (widen st (fun _ hit => Working.free e hit))
  apply Eq.trans _ e.count
  apply fixed same
  intro x hx away
  apply away
  simpa only [show word 0 = 0#64 from rfl,BitVec.add_zero] using
    (slice (p:=context s+32) (k:=0) (by decide : 0+8 ≤ 40)
      (by simpa [word] using hx : Contains (context s+32+word 0) 8 x))

end Libp2p.ShellListen.ARM64.Windows
