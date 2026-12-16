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



theorem callInvalid (e : Boundary c p s) (good : connected c.q) (key : found c.q)
    (ac : ¬accept c.q) (l35 : Live c p s t 35) (armed : Ready s t)
    (mem : t.mem = (buffered c p s).mem)
    (sp : t.regs.get? .x2 = some c.frame) (st : t.regs.get? .x10 = some c.state)
    (src : t.regs.get? .x11 = some (c.frame+40)) :
    ∃ u v recd, Segment c.base c.caller t (invalidPath c) u ∧ Piece c p u v .invalid recd ∧
      Live c p s v 36 ∧ v.regs.get? .x2 = some c.frame ∧
      Delta p c.rest (spills c p s) v ∧ Delta p c.scratch (result c p s) v ∧
      controls v = nextFlags c s := by
  let m35 := t
  let m36 := enterInvalid c.base m35
  obtain ⟨h35,stable⟩ := transferInvalid e l35
  have r35 : Recorded c (event c.base 35) m35 m36 := h35.recorded rfl
  have atCall : Args c m36 (c.base+1440) (c.base+144) (c.frame+40) := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_⟩
    · unfold m36; rw [enterInvalid,read_put_other _ _ _ _ (by decide),read_put,linkInvalid]
    all_goals simp (disch := decide) only [m36,m35,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterDelivery_other,enterInvalid_other,sp,st,src,BitVec.add_zero]
  have armed' : Ready s m36 :=
    (((armed.set .nextPC _ rfl).set .nextPC _ rfl).set .x1 _ rfl).set .PC _ rfl
  have valid := (validScores e.valid good key).2
  have entry := e.rejectEntry good key ac valid m36 stable armed'.fp armed'.gprs atCall mem
  have gate : connected c.q ∧ found c.q := ⟨good,key⟩
  have before : Delta p c.scratch s m36 := (bufferedDelta e).same mem
  have equality := before.score c
  unfold result reference at equality
  rw [if_pos gate,if_neg ac,if_pos gate,if_neg ac] at equality

  obtain ⟨xs,v,run,⟨sy,pc,stack,_⟩,value,foot,_⟩ := ScoreInvalid.RISCV64.verified entry
  obtain ⟨_,ram⟩ := ScoreInvalid.RISCV64.frameAfter entry run
  have floating : BehaviourPenalty.RISCV64.Control (m36.regs.get? .fcsr) (m36.regs.get? .mstatus)
      (v.regs.get? .fcsr) (v.regs.get? .mstatus) ∧ controls v = nextFlags c s := by
    have fp := value.2.2
    rw [nextFlags,if_pos gate,if_neg ac,← armed'.fp]
    change (if ScoreInvalid.active (reject c.q) then _ else _) at fp
    split at fp
    · rename_i active
      obtain ⟨_,_,initF,initM,endF,endM⟩ := fp.1.floating
      rw [if_pos active]
      constructor
      · rw [initF,initM,endF,endM]
        exact .flags (.same _ _) _
      · unfold controls ScoreDelivery.RISCV64.controls
        rw [initF,initM,endF,endM]
        rfl
    · rename_i disabled
      rw [if_neg disabled]
      obtain ⟨f,m⟩ := fp
      unfold controls ScoreDelivery.RISCV64.controls
      rw [f,m]
      exact ⟨.same _ _,rfl⟩
  have localStable : Stable p m36 v := by
    refine ⟨?_,sy.tags,sy.effects,sy.cycles,sy.choices,ram,floating.1⟩
    intro r ok fc ms
    apply sy.registers
    cases r <;> first | rfl | contradiction
  have stV := stable.thenUnchanged localStable armed'.fp
  have d : Delta p c.rest (spills c p s) v :=
    ((bufferedRest e).same (u:=m36) mem).chain (Q:=(invalidCall c).owned) foot (invalidOwned e valid)
  have same : Delta p c.scratch (result c p s) v := by
    rw [result,reference,if_pos gate,if_neg ac]
    exact equality.same value.1
  exact ⟨m36,v,_,r35 (.done _),⟨good,key,ac,entry,xs,run,rfl⟩,
    ⟨stV,keepImage e (ownedChange e d) (fun _ h => h),pc⟩,stack,d,same,floating.2⟩

end Libp2p.OnPartialScore.RISCV64
