import Proofs.OnPartialScoreRISCV64Writes
noncomputable section
namespace Libp2p.OnPartialScore.RISCV64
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



theorem callDelivery (e : Boundary c p s) (good : connected c.q) (key : found c.q)
    (ac : accept c.q) (l33 : Live c p s t 33) (armed : Ready s t)
    (mem : t.mem = (buffered c p s).mem)
    (sp : t.regs.get? .x2 = some c.frame) (st : t.regs.get? .x10 = some c.state)
    (src : t.regs.get? .x11 = some (c.frame+40)) :
    ∃ u v recd, Segment c.base c.caller t (deliverPath c) u ∧ Piece c p u v .deliver recd ∧
      Live c p s v 34 ∧ v.regs.get? .x2 = some c.frame ∧
      Delta p c.rest (spills c p s) v ∧ Delta p c.scratch (result c p s) v ∧
      controls v = nextFlags c s := by
  let m33 := t
  let m34 := enterDelivery c.base m33
  obtain ⟨h33,stable⟩ := transferDelivery e l33
  have r33 : Recorded c (event c.base 33) m33 m34 := h33.recorded rfl
  have atCall : Args c m34 (c.base-10256) (c.base+136) (c.frame+40) := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_⟩
    · unfold m34; rw [enterDelivery,read_put_other _ _ _ _ (by decide),read_put,linkDelivery]
    all_goals simp (disch := decide) only [m34,m33,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterDelivery_other,enterInvalid_other,sp,st,src,BitVec.add_zero]
  have armed' : Ready s m34 :=
    (((armed.set .nextPC _ rfl).set .nextPC _ rfl).set .x1 _ rfl).set .PC _ rfl
  have valid := (validScores e.valid good key).1
  have entry := e.acceptEntry good key ac valid m34 stable armed'.fp armed'.gprs atCall mem
  have gate : connected c.q ∧ found c.q := ⟨good,key⟩
  have before : Delta p c.scratch s m34 := (bufferedDelta e).same mem
  have equality := before.score c
  unfold result reference at equality
  rw [if_pos gate,if_pos ac,if_pos gate,if_pos ac] at equality

  obtain ⟨xs,ys,v,run,⟨sy,pc,stack,_⟩,value,_⟩ := ScoreDelivery.RISCV64.verified entry
  have foot := ScoreDelivery.RISCV64.footprint entry value
  have localStable : Stable p m34 v := ⟨sy.registers,sy.tags,sy.effects,sy.cycles,sy.choices,sy.ordinary,sy.control⟩
  have stV := stable.thenUnchanged localStable armed'.fp
  have d : Delta p c.rest (spills c p s) v :=
    ((bufferedRest e).same (u:=m34) mem).chain (Q:=(deliveryCall c).owned) foot (deliveryOwned e valid)
  have same : Delta p c.scratch (result c p s) v := by
    rw [result,reference,if_pos gate,if_pos ac]
    exact equality.chain (Q:=(deliveryCall c).localMem.Contains) value.1 (fun _ h => .inr h)
  refine ⟨m34,v,_,r33 (.done _),⟨good,key,ac,entry,xs,ys,run,rfl⟩,
    ⟨stV,keepImage e (ownedChange e d) (fun _ h => h),pc⟩,stack,d,same,?_⟩
  rw [nextFlags,if_pos gate,if_pos ac]
  refine value.2.2.trans ?_
  unfold ScoreDelivery.RISCV64.finalFlags
  have sameCtrl : ScoreDelivery.RISCV64.controls m34 = ScoreDelivery.RISCV64.controls s := armed'.fp
  rw [sameCtrl]

end Libp2p.OnPartialScore.RISCV64
