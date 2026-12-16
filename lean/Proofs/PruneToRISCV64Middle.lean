import Proofs.PruneToRISCV64Conversion
import Proofs.PruneToRISCV64Transfer
noncomputable section
namespace Libp2p.PruneTo.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


theorem convertRun (e : Boundary c p s) (h : Stable p s t) (mem : t.mem = (joined c p s).mem)
    (stack : t.regs.get? .x2 = some c.frame)
    (entry : BackoffSecs.RISCV64.Entry p t (c.base-64) (c.frame+24) (c.frame+96) (c.base+148)) :
    ∃ u, BackoffSecs.RISCV64.Run p t u (c.base-64) (c.frame+24) (c.frame+96) (c.base+148) ∧
      Live c p s u 37 ∧ u.regs.get? .x2 = some c.frame ∧ u.mem = (converted c p s).mem := by
  obtain ⟨u,run,⟨kept,ordinary⟩,_,out⟩ := BackoffSecs.RISCV64.refinement entry
  have stable : Stable p s u := h.trans ⟨fun r hr => kept.registers r (by
    cases r <;> first | rfl | contradiction),kept.tags,kept.effects,kept.cycles,kept.choices,ordinary⟩
  have arg : BackoffSecs.RISCV64.milliseconds p t (c.frame+24) = c.q.duration := by
    change loadWord p t _ = _
    rw [sameRead p mem]
    unfold joined extendBackoff
    exact latest e (storeWord p (storeWord p (storeWord p (spills c p s)
      (cell c.state c.q+16) (deadline c.q)) (c.frame+72) (peerOffset c.q))
      (c.frame+80) (topicOffset c.q)) (a:=c.frame+24) (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) c.q.duration
  have convertedMem : u.mem = (converted c p s).mem := by
    unfold BackoffSecs.RISCV64.referenceMemory BackoffSecs.RISCV64.resultWord at out
    rw [arg] at out
    exact out.trans (storeEq mem (c.frame+96) (seconds c.q) p)
  have delta := (savedDelta e).chain ((changed e).same convertedMem) (inside e)
  exact ⟨u,run.serial,⟨stable,keepImage e delta (fun _ h => h),
    BackoffSecs.RISCV64.PruneCall.return_pc run.serial⟩,
    (kept.registers .x2 rfl).trans stack,convertedMem⟩

theorem sendRun (e : Boundary c p s) (l37 : Live c p s t 37)
    (sp : t.regs.get? .x2 = some c.frame) (mem : t.mem = (converted c p s).mem) :
    ∃ u, Segment c.base c.caller t (middle c) u ∧ Stable p s u ∧
      u.mem = (converted c p s).mem ∧ GSSendPrune.RISCV64.Boundary c.prune p u := by
  let m37 := t
  have ok37 : c.readable (c.frame+8) 8 := ⟨rfl,.inl (.inr (.inl rfl))⟩
  have read37 : loadWord p m37 (c.frame+8) = c.state := savedState e ((changed e).same mem)
  let m38 := advanceRegister c.base 37 m37 .x10 c.state
  obtain ⟨h37,l38⟩ := l37.load (j:=38) (ptr:=c.frame) (a:=c.frame+8) (word:=c.state) e
    (.Regidx 2) (.Regidx 10) 8 .x10 id rfl ok37 (e.aligned _ (.inl ok37)) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans sp)) read37 put10 rfl (by decide) rfl
  have r37 : Recorded c (event c.base 37 (some (c.frame+8,8))) m37 m38 := by
    apply h37.recorded
    change event c.base 37 ((t.regs.get? .x2).map (fun y => (y + (8#64),8))) = _
    rw [sp]; rfl
  have sp38 : m38.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m38,m37,advance_other,sp]
  have ex38 := Observed.RISCV64.execute_addi (prepared c.base 38 m38) _ (.Regidx 2) (.Regidx 11) 32 _
    (read_x2 _ _ ((prepare_read (by decide)).trans sp38)) (put11 _ _)
  let m39 := advanceRegister c.base 38 m38 .x11 (c.frame+32)
  obtain ⟨h38,l39⟩ := l38.writeReg (j:=39) e .x11 (c.frame+32) rfl (by decide) rfl ex38
  have r38 : Recorded c (event c.base 38) m38 m39 := h38.recorded rfl
  obtain ⟨edge,stable⟩ := transferPrune e l39
  have r39 : Recorded c (event c.base 39) m39 (enterPrune c.base m39) := edge.recorded rfl
  refine ⟨_,r37 (r38 (r39 (.done _))),stable,mem,e.send _ stable (read_put _ _ _) ?_ ?_ ?_ ?_ mem⟩
  · rw [enterPrune,read_put_other _ _ _ _ (by decide),read_put,linkPrune]
  all_goals simp (disch := decide) only [m39,m38,m37,advance_other,advance_known,enterPrune_other,sp]

end Libp2p.PruneTo.RISCV64
