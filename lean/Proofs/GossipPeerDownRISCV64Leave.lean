import Proofs.GossipPeerDownRISCV64Plan
noncomputable section
namespace Libp2p.GossipPeerDown.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 put28)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}




variable {cell topic count : Word} {row : Row} {plan : Plan}

theorem locate {a : Site} (inText : a ∈ sites) : ∃ i : Fin 59, a = siteAt i := by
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


theorem segment_unique {base stop : Word} {xs ys : List Observation}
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

theorem leave (e : Boundary c p s) (ok : Uniform c plan)
    (h : Live c p s t 21) (sp : t.regs.get? .x2 = some c.frame) (d : Delta p c.owned s t)
    (slots : Slots c p t cell topic count) (cc : t.regs.get? .x10 = some cell) (tt : t.regs.get? .x11 = some topic)
    (occ : c.a.atRow cell topic row) (fields : Fields c.a (loadWord p t) cell topic row)
    (on : active row) :
    ∃ u, Leave p c plan cell topic row t u ∧ Live c p s u 29 ∧
      u.regs.get? .x2 = some c.frame ∧ Delta p c.owned s u ∧ Slots c p u cell topic count ∧ u.regs.get? .x10 = some cell ∧ u.regs.get? .x11 = some topic ∧
      agrees c.a (loadWord p u) (removed .riscv64 cell topic row (loadWord p t)) ∧
      controls u = rowFlags (controls t) row ∧ Nested c plan cell topic row ∧
      ∀ other v, Leave p c other cell topic row t v → v = u := by
  by_cases yes : joined row
  · obtain ⟨a,r1,h1,sp1,m1,f1,c1,t1⟩ := insideMesh e h sp occ fields cc tt yes
    have inputs : Fields c.a (loadWord p a) cell topic row := by rw [sameRead p m1]; exact fields
    have slots1 : Slots c p a cell topic count := slotsEqual m1 slots

    obtain ⟨b,v,r2,child,h2,sp2,d2,slots2,post,fp⟩ :=
      ok cell topic row e h1 (d.same m1) sp1 slots1 c1 t1 occ inputs on yes
    obtain ⟨u,r3,h3,sp3,m3,f3,c3,t3⟩ := reloaded e h2 sp2 slots2
    refine ⟨u,?_,h3,sp3,d2.same m3,slotsEqual m3 slots2,c3,t3,?_,?_,?_,?_⟩
    · simp only [Leave,if_pos yes]
      exact ⟨b,v,r1.append r2,child.run,r3⟩
    · rw [sameRead p m3,← sameRead p m1]
      exact post
    · simp only [rowFlags,if_pos on,if_pos yes,f3,fp,f1]
    · exact fun _ _ => ⟨child.bound,child.front,child.middle,child.rear⟩
    · intro other out alt
      simp only [Leave,if_pos yes] at alt
      obtain ⟨w,x,front,body,back⟩ := alt
      have same := segment_unique front (r1.append r2) rfl
      subst w
      have ends := (child.unique _ _ _ _ body).2.2.2
      subst x
      exact segment_unique back r3 rfl
  · have no : row.leave.departure.member &&& 2#64 = 0 := Classical.byContradiction yes
    obtain ⟨u,r1,h1,sp1,m1,f1,c1,t1⟩ := outsideMesh e h sp occ fields cc tt no
    refine ⟨u,?_,h1,sp1,d.same m1,slotsEqual m1 slots,c1,t1,?_,?_,?_,?_⟩
    · simpa only [Leave,if_neg yes] using r1
    · simp only [removed,if_neg yes,sameRead p m1]
      exact fun _ _ => rfl
    · simp only [rowFlags,if_pos on,if_neg yes,f1]
    · exact fun _ j => False.elim (yes j)
    · intro other out alt
      simp only [Leave,if_neg yes] at alt
      exact segment_unique alt r1 rfl

end Libp2p.GossipPeerDown.RISCV64
