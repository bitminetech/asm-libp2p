import Proofs.ShellListenX86_64WindowsLeave
namespace Libp2p.ShellListen.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {q : Request}

def Protected (s : Cpu) (x : Word) :=
  ∃ j : Nat, 248 ≤ j ∧ j+8 ≤ 296 ∧ Region (frame s+word j) 8 x

def Workspace (s : Cpu) (x : Word) := stack s x ∧ ¬Protected s x

theorem saved.keep {P : Word → Prop} (h : saved s m) (st : Stable P m n)
    (sep : ∀ x, P x → ¬Protected s x) : saved s n := by
  have field (j : Nat) (lo : 248 ≤ j) (hi : j+8 ≤ 296) :
      n.readSize .q (frame s+word j) = m.readSize .q (frame s+word j) :=
    fixed st (fun x hit w => sep x w ⟨j,lo,hi,hit⟩)
  unfold saved
  rw [field 288 (by decide) (by decide),
      field 280 (by decide) (by decide),
      field 272 (by decide) (by decide),
      field 264 (by decide) (by decide),
      field 256 (by decide) (by decide),
      field 248 (by decide) (by decide)]
  exact h

theorem protectSlot (s : Cpu) (j : Nat) (hi : j+8 ≤ 296) :
    ∀ x, Region (frame s+word j) 8 x → stack s x :=
  stackSlot s j hi

theorem spaceSlot (s : Cpu) (j : Nat) (lo : 0 ≤ j) (hi : j+8 ≤ 248) :
    ∀ x, Region (frame s+word j) 8 x → Workspace s x := by
  intro x hit
  refine ⟨stackSlot s j (by omega) x hit,?_⟩
  rintro ⟨k,left,right,inside⟩
  exact apart (by omega : j+8 ≤ 320) (by omega : k+8 ≤ 320) (by omega) hit inside

theorem Good.temp {old : Mem} (h : Good s q old m) (st : Stable (Workspace s) m n) :
    Good s q old n :=
  ⟨thenWrite h.stable (widen st (fun _ hit => .inl hit.1)),
    fun x away => (st x (fun hit => away hit.1)).trans (h.same x away),
    h.save.keep st (fun _ hit => hit.2)⟩

theorem tempOnly (st : Stable (Workspace s) m n) : Stable (stack s) m n :=
  widen st (fun _ hit => hit.1)

theorem below (s : Cpu) : ∀ x, Region (low s) 8 x → Workspace s x := by
  intro x hit
  constructor
  · apply slice (p:=low s) (k:=0) (n:=8) (c:=304) (by decide)
    simpa [word] using hit
  · rintro ⟨j,hj,top,inside⟩
    have shift : frame s+word j = low s+word (8+j) := by
      simp [low,word,BitVec.ofNat_add,← BitVec.add_assoc,BitVec.sub_add_cancel]
    rw [shift] at inside
    obtain ⟨m,hm,rfl⟩ := hit
    obtain ⟨n,hn,eq⟩ := inside
    simp only [BitVec.add_assoc,BitVec.add_right_inj,word,← BitVec.ofNat_add] at eq
    have z := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_ofNat] at z
    omega

theorem linkInside (s : Cpu) : ∀ x, Region (link s) 8 x → Workspace s x := by
  intro x hit
  apply below
  have addr : link s = low s + word 0 := by simp [link,low,word,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rw [addr] at hit
  exact slice (k:=0) (by decide) hit

theorem push (s : Cpu) (m : Mem) (back : Word) :
    Stable (Workspace s) m (store m (link s) back) := by
  unfold store
  exact (reflStable (Workspace s) m).word (v:=back) (linkInside s)

variable {old : Mem} {p : Request}

theorem saved.output (e : Boundary r b s q) (h : saved s m)
    (st : Stable (output s q) m n) : saved s n := by
  apply h.keep st
  rintro x hit ⟨j,lo,hi,inside⟩
  exact e.stackFree _ (protectSlot s j (by omega) x inside) hit

theorem localGood (stable : Stable (stack s) s.mem m) (save : saved s m) : Good s q s.mem m :=
  ⟨localOnly stable,stable,save⟩

theorem Good.change (e : Boundary r b s q) (h : Good s q old m) (p v : Word)
    (inside : ∀ x, Region p 8 x → output s q x) :
    Good s q (store old p v) (store m p v) := by
  have changed : Stable (output s q) m (store m p v) := by
    unfold store
    exact (reflStable (output s q) m).word (v:=v) inside
  exact ⟨thenWrite h.stable (widen changed (fun _ hit => .inr (.inl hit))),h.same.word,h.save.output e changed⟩

theorem Good.recordWord (e : Boundary r b s q) (h : Good s q old m)
    (i : Nat) (hi : i+8 ≤ 40) (v : Word) :
    Good s q (store old (result s+word i) v) (store m (result s+word i) v) :=
  Good.change e h _ _ (fun _ hit => slice hi hit)


def cursor (s : Cpu) (_q : Request) (v : Cpu) :=
  v.regs.rbx = context s ∧ v.regs.rbp = input s ∧
  v.regs.r12 = result s

def Working (s : Cpu) (q : Request) (x : Word) :=
  Workspace s x ∨ extra s q x ∨ output s q x

theorem Working.inside {x : Word} (h : Working s q x) : owned s q x :=
  h.elim (fun w => .inl w.1) (fun r => r.elim (fun e => .inr (.inr (.inr e))) (fun o => .inr (.inl o)))

theorem Working.unused (e : Boundary r b s q) {x : Word} (h : Working s q x) : ¬Protected s x := by
  rintro ⟨j,lo,hi,hit⟩
  rcases h with wk | native | out
  · exact wk.2 ⟨j,lo,hi,hit⟩
  · exact e.saveFree x native (slice (by omega : j+8 ≤ 296) hit)
  · exact e.stackFree x (protectSlot s j (by omega) x hit) out

theorem Working.free (e : Boundary r b s q) {x : Word} (h : Working s q x) : ¬pending s x :=
  e.distinct _ (h.elim (fun wk => .inl wk.1) (fun r => .inr r.symm))

theorem prepareFrame (e : Boundary r b s q) (st : Stable (Working s q) (initial s) m) :
    Good s q m m ∧ m.readSize .q (context s+32) = word q.count := by
  have loc : Stable (stack s) s.mem (initial s) := spillOk6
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
      (by simpa [word] using hx : Region (context s+32+word 0) 8 x))

end Libp2p.ShellListen.X86_64.Windows
