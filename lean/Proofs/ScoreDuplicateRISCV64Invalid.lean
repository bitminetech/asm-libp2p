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



theorem callInvalid (e : Boundary c p s)
    (ac : penalize c.q) (l38 : Live c p s t 38) (armed : Ready s t)
    (mem : t.mem = (buffered 1 c p s).mem)
    (sp : t.regs.get? .x2 = some c.frame) (st : t.regs.get? .x10 = some c.state)
    (src : t.regs.get? .x11 = some (c.frame+40)) :
    ∃ u v recd, Segment c.base c.caller t (invalidPath c) u ∧ Piece c p u v .invalid recd ∧
      Live c p s v 39 ∧ v.regs.get? .x2 = some c.frame ∧
      Delta p c.rest (spills c p s) v ∧ Delta p c.scratch (result c p s) v ∧
      controls v = nextFlags c s := by
  let m38 := t
  let m39 := enterInvalid c.base m38
  obtain ⟨h38,stable⟩ := transferInvalid e l38
  have r38 : Recorded c (event c.base 38) m38 m39 := h38.recorded rfl
  have atCall : Args c m39 (c.base+11280) (c.base+156) (c.frame+40) := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_⟩
    · unfold m39; rw [enterInvalid,read_put_other _ _ _ _ (by decide),read_put,linkInvalid]
    all_goals simp (disch := decide) only [m39,m38,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,sp,st,src,BitVec.add_zero]
  have armed' : Ready s m39 :=
    (((armed.set .nextPC _ rfl).set .nextPC _ rfl).set .x1 _ rfl).set .PC _ rfl
  have valid := e.valid.invalid
  have entry := e.rejectEntry ac valid m39 stable armed'.fp armed'.gprs atCall mem
  have nr : ¬record c.q := by
    intro h
    have hx : c.q.status = 2 := ac
    rw [h.1] at hx
    contradiction
  have gate : accept c.q ∨ penalize c.q := .inr ac
  have na : ¬accept c.q := by
    intro h
    have hx := h.1
    rw [show c.q.status = 2 from ac] at hx
    contradiction
  have before : Delta p c.scratch s m39 := (bufferedDelta 1 e).same mem
  have equality := before.score c
  unfold result reference at equality
  rw [if_neg nr,if_neg na,if_pos ac,if_neg nr,if_neg na,if_pos ac] at equality

  obtain ⟨xs,v,run,⟨sy,pc,stack,_⟩,value,foot,_⟩ := ScoreInvalid.RISCV64.verified entry
  obtain ⟨_,ram⟩ := ScoreInvalid.RISCV64.frameAfter entry run
  have floating : BehaviourPenalty.RISCV64.Control (m39.regs.get? .fcsr) (m39.regs.get? .mstatus)
      (v.regs.get? .fcsr) (v.regs.get? .mstatus) ∧ controls v = nextFlags c s := by
    have fp := value.2.2
    rw [nextFlags,if_pos gate,if_neg na,← armed'.fp]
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
  have localStable : Stable p m39 v := by
    refine ⟨?_,sy.tags,sy.effects,sy.cycles,sy.choices,ram,floating.1⟩
    intro r ok fc ms
    apply sy.registers
    cases r <;> first | rfl | contradiction
  have stV := stable.thenUnchanged localStable armed'.fp
  have d : Delta p c.rest (spills c p s) v :=
    ((bufferedRest 1 e).same (u:=m39) mem).chain (Q:=(invalidCall c).owned) foot (invalidOwned e valid)
  have same : Delta p c.scratch (result c p s) v := by
    rw [result,reference,if_neg nr,if_neg na,if_pos ac]
    exact equality.same value.1
  exact ⟨m39,v,_,r38 (.done _),⟨ac,entry,xs,run,rfl⟩,
    ⟨stV,keepImage e (ownedChange e d) (fun _ h => h),pc⟩,stack,d,same,floating.2⟩

end Libp2p.ScoreDuplicate.RISCV64
