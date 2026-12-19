import Proofs.MeshRemoveRISCV64Finish
noncomputable section
namespace Libp2p.MeshRemove.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


theorem locate {a : Site} (inText : a ∈ sites) : ∃ i : Fin 16, a = siteAt i := by
  obtain ⟨i,h,rfl⟩ := List.mem_iff_getElem.mp inText
  exact ⟨⟨i,h⟩,rfl⟩

theorem cancelAdd {a b d : Word} (h : a + b = a + d) : b = d := by bv_omega

theorem distinct {a b : Site} (ha : a ∈ sites) (hb : b ∈ sites) (base : Word)
    (eq : some (base + word a.offset) = some (base + word b.offset)) : a = b := by
  obtain ⟨i,rfl⟩ := locate ha
  obtain ⟨j,rfl⟩ := locate hb
  rw [layout,layout] at eq
  have hx := cancelAdd (Option.some.inj eq)
  have n := congrArg BitVec.toNat hx
  simp only [word,BitVec.toNat_ofNat] at n
  exact congrArg siteAt (Fin.ext (by omega))


theorem segments {base stop : Word} {xs ys : Events}
    (one : Segment base stop s xs t) (two : Segment base stop s ys u) (len : xs.length = ys.length) : t = u := by
  induction one generalizing u ys with
  | done => cases two <;> simp_all
  | next a _ inside pc _ _ retire _ ih =>
    cases two with
    | done => simp at len
    | next b _ inside' pc' _ _ retire' rest =>
      cases distinct inside inside' _ (pc.symm.trans pc')
      cases (EStateM.Result.ok.inj (retire.symm.trans retire')).2
      exact ih rest (Nat.succ.inj len)

structure Complete (c : Call) (p : Mapping) (s : Machine)
    (xs : Events) (ys : ChildEvents) (zs : Events) (t : Machine) : Prop where
  run : Run c p s xs ys zs t
  abi : ABI c p s t
  value : Value c p s t
  front : ScoreMeshLeave.RISCV64.Safe c.child xs
  middle : ScoreMeshLeave.RISCV64.Traffic c.child ys
  rear : ScoreMeshLeave.RISCV64.Safe c.child zs
  bound : (lead c).length + xs.length + ys.length + zs.length + (tailTrace c).length ≤ 1006
  unique : ∀ l r m u, Run c p s l r m u → l = xs ∧ r = ys ∧ m = zs ∧ u = t

theorem verified (c : Call) :
    ∃ xs ys zs, ∀ {p s}, Boundary c p s → ∃ t, Complete c p s xs ys zs t := by
  obtain ⟨xs,ys,zs,call⟩ := ScoreMeshLeave.RISCV64.verified c.child
  refine ⟨xs,ys,zs,?_⟩
  intro p s e
  obtain ⟨t,pre,h⟩ := enter e
  have entry := enterChildBoundary e h
  obtain ⟨v,ok⟩ := call entry
  obtain ⟨u,post,abi,value⟩ := exitBody e (ready e h ok.abi ok.value)
  refine ⟨u,⟨t,v,pre,h.pc,ok.checked.run,ok.abi.2.1,post⟩,abi,value,ok.front,ok.middle,ok.rear,?_,?_⟩
  · have := ok.bound
    simp [lead,tailTrace]
    omega
  · rintro l r m w ⟨t',v',pre',_,run,_,post'⟩
    have := segments pre pre' rfl
    subst t'
    obtain ⟨rfl,rfl,rfl,rfl⟩ := ok.checked.unique entry run
    exact ⟨rfl,rfl,rfl,segments post' post rfl⟩

theorem safe (c : Call) : Safe c (lead c) ∧ Safe c (tailTrace c) := by
  simp [Safe,lead,tailTrace,event,Call.readable,Call.localWord,Call.field,Call.counter]

theorem footprint (e : Boundary c p s) (v : Value c p s t) : Footprint c p s t := by
  have wc : c.writable c.cell := .inr (.inl rfl)
  have wt : c.writable (c.topic+288) := .inr (.inr (.inl rfl))
  have h := Delta.word e (touched e) wc (wordOwned e wc) (remaining c.q)
  have goal := Delta.word e h wt (wordOwned e wt) (c.q.mesh-1)
  have d : Delta p c.owned s (result c p s) := by
    simpa only [scored,result,update,reference,ScoreMeshLeave.reference] using goal
  exact d.chain (Q:=c.stackBytes) v.1 (stackInc c)

theorem publicTrace : PublicTraceClaim := by
  intro c p q s t e f
  obtain ⟨xs,ys,zs,all⟩ := verified c
  obtain ⟨u,a⟩ := all e
  obtain ⟨v,b⟩ := all f
  refine ⟨xs,ys,zs,u,v,a.run,b.run,?_⟩
  intro _ _ _ _ _ _ _ _ h k
  obtain ⟨rfl,rfl,rfl,rfl⟩ := a.unique _ _ _ _ h
  obtain ⟨rfl,rfl,rfl,rfl⟩ := b.unique _ _ _ _ k
  exact ⟨rfl,rfl,rfl,a.value.2.1.trans b.value.2.1.symm⟩

theorem checked (e : Boundary c p s) :
    ∃ xs ys zs t, Run c p s xs ys zs t ∧ Complete c p s xs ys zs t := by
  obtain ⟨xs,ys,zs,all⟩ := verified c
  obtain ⟨u,h⟩ := all e
  exact ⟨_,_,_,u,h.run,h⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro c p s e
    obtain ⟨_,_,_,_,run,h⟩ := checked e
    exact ⟨_,_,_,_,run,footprint e h.value,(safe c).1,(safe c).2,h.front,h.middle,h.rear⟩
  have effects : EffectsClaim := by
    intro c p s e
    obtain ⟨_,_,_,_,run,h⟩ := checked e
    exact ⟨_,_,_,_,run,h.abi,h.value⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,
    ⟨by decide +kernel,ScoreMeshLeave.RISCV64.equal.timing,publicTrace⟩,effects⟩
  all_goals
    intro c p s e
    obtain ⟨_,_,_,_,run,h⟩ := checked e
  · exact ⟨_,_,_,_,run,h.value,h.value.2.1⟩
  · exact ⟨_,_,_,_,run,h.abi⟩
  · exact ⟨_,_,_,_,run,h.bound,h.abi.2.1,fun _ _ _ _ other => h.unique _ _ _ _ other⟩
  · exact ⟨_,_,_,_,run,h.value,footprint e h.value⟩

end Libp2p.MeshRemove.RISCV64
