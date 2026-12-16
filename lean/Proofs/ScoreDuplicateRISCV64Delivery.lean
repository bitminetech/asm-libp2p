import Proofs.ScoreDuplicateRISCV64Writes
noncomputable section
namespace Libp2p.ScoreDuplicate.RISCV64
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



theorem callDelivery (e : Boundary c p s)
    (ac : accept c.q) (l31 : Live c p s t 31) (armed : Ready s t)
    (mem : t.mem = (buffered 0 c p s).mem)
    (sp : t.regs.get? .x2 = some c.frame) (st : t.regs.get? .x10 = some c.state)
    (src : t.regs.get? .x11 = some (c.frame+40)) :
    ∃ u v recd, Segment c.base c.caller t (deliverPath c) u ∧ Piece c p u v .deliver recd ∧
      Live c p s v 32 ∧ v.regs.get? .x2 = some c.frame ∧
      Delta p c.rest (spills c p s) v ∧ Delta p c.scratch (result c p s) v ∧
      controls v = nextFlags c s := by
  let m31 := t
  let m32 := enterDelivery c.base m31
  obtain ⟨h31,stable⟩ := transferDelivery e l31
  have r31 : Recorded c (event c.base 31) m31 m32 := h31.recorded rfl
  have atCall : Args c m32 (c.base-416) (c.base+128) (c.frame+40) := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_⟩
    · unfold m32; rw [enterDelivery,read_put_other _ _ _ _ (by decide),read_put,linkDelivery]
    all_goals simp (disch := decide) only [m32,m31,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,sp,st,src,BitVec.add_zero]
  have armed' : Ready s m32 :=
    (((armed.set .nextPC _ rfl).set .nextPC _ rfl).set .x1 _ rfl).set .PC _ rfl
  have valid := e.valid.deliver
  have entry := e.acceptEntry ac valid m32 stable armed'.fp armed'.gprs atCall mem
  have nr : ¬record c.q := by
    intro h
    have hx : c.q.status = 1 := ac.1
    rw [h.1] at hx
    contradiction
  have gate : accept c.q ∨ penalize c.q := .inl ac
  have before : Delta p c.scratch s m32 := (bufferedDelta 0 e).same mem
  have equality := before.score c
  unfold result reference at equality
  rw [if_neg nr,if_pos ac,if_neg nr,if_pos ac] at equality

  obtain ⟨xs,ys,v,run,⟨sy,pc,stack,_⟩,value,_⟩ := ScoreDelivery.RISCV64.verified entry
  have foot := ScoreDelivery.RISCV64.footprint entry value
  have localStable : Stable p m32 v := ⟨sy.registers,sy.tags,sy.effects,sy.cycles,sy.choices,sy.ordinary,sy.control⟩
  have stV := stable.thenUnchanged localStable armed'.fp
  have d : Delta p c.rest (spills c p s) v :=
    ((bufferedRest 0 e).same (u:=m32) mem).chain (Q:=(deliveryCall c).owned) foot (deliveryOwned e valid)
  have same : Delta p c.scratch (result c p s) v := by
    rw [result,reference,if_neg nr,if_pos ac]
    exact equality.chain (Q:=(deliveryCall c).localMem.Contains) value.1 (fun _ h => .inr h)
  refine ⟨m32,v,_,r31 (.done _),⟨ac,entry,xs,ys,run,rfl⟩,
    ⟨stV,keepImage e (ownedChange e d) (fun _ h => h),pc⟩,stack,d,same,?_⟩
  rw [nextFlags,if_pos gate,if_pos ac]
  refine value.2.2.trans ?_
  unfold ScoreDelivery.RISCV64.finalFlags
  have sameCtrl : ScoreDelivery.RISCV64.controls m32 = ScoreDelivery.RISCV64.controls s := armed'.fp
  rw [sameCtrl]

end Libp2p.ScoreDuplicate.RISCV64
