import Proofs.OnAcceptedRISCV64Branch
import Proofs.OnAcceptedRISCV64Prefix
noncomputable section
namespace Libp2p.OnAccepted.RISCV64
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



theorem clockAt (e : Boundary c p s) (h : Delta p c.localMem.Contains s t) :
    loadWord p t c.clock = c.q.allocation.now := by
  refine Eq.trans ?_ e.inputs.time
  apply mapped_equal
  intro j hj
  apply Delta.outside e h (fun _ a => .inl a)
  exact .inr (.inr (.inl (region_contains_offset _ e.timeValid _ hj)))

def stage (c : Call) : List Observation :=
  [event c.base 5 (some (c.clock,8)),event c.base 6 (some (c.frame+40,8)),event c.base 7 (some (c.frame+48,8)),event c.base 8,event c.base 9,event c.base 10]

theorem enter (e : Boundary c p s) (l : Live c p s t 5) (m : t.mem = (spills c p s).mem)
    (sp : t.regs.get? .x2 = some c.frame) (state : t.regs.get? .x10 = some c.state)
    (clk : t.regs.get? .x13 = some c.clock) :
    ∃ u, SegmentAt c t (stage c) u ∧ Stable p s u ∧
      Args c u (c.base+9664) (c.base+44) c.state (c.frame+40) (c.frame+56) ∧
      u.mem = (setupMem c p s).mem := by
  let m5 := t
  have l5 := l
  have ptr5 : m5.regs.get? .x13 = some (c.clock) := by
    simp (disch := decide) only [m5,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,sp,state,clk,BitVec.add_zero]
  have ok5 : c.readable (c.clock) 8 := ⟨rfl,.inr (.inl rfl)⟩
  have read5 : loadWord p m5 (c.clock) = c.q.allocation.now := by
    exact clockAt e ((spillChange e).same m)
  let m6 := advanceRegister c.base 5 m5 .x14 (c.q.allocation.now)
  obtain ⟨h5,l6⟩ := l5.load (j:=6) (ptr:=(c.clock)) (a:=c.clock) (word:=c.q.allocation.now) e
    (.Regidx 13) (.Regidx 14) 0 .x14 id rfl ok5 (alignRead e ok5) (BitVec.add_zero _)
    (reg13 _ _ ((prepare_read (by decide)).trans ptr5))
    read5 put14 rfl (by decide) rfl
  have r5 : Recorded c (event c.base 5 (some (c.clock,8))) m5 m6 := by
    apply h5.recorded
    change event c.base 5 ((m5.regs.get? .x13).map (fun y => (y + (0#64),8))) = _
    rw [ptr5]; simp
  have ptr6 : m6.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m6,m5,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,sp,state,clk,BitVec.add_zero]
  let m7 := storeAdvanced p c.base 6 m6 (c.frame+40) (0#64)
  obtain ⟨h6,l7⟩ := l6.store (j:=7) (word:=0#64) (ptr:=c.frame) (a:=c.frame+40) e
    (.Regidx 0) (.Regidx 2) 40 rfl (.inl (.inr (.inr (.inr (.inr (.inl rfl))))) : c.writable (c.frame+40)) (alignWrite e (.inl (.inr (.inr (.inr (.inr (.inl rfl))))) : c.writable (c.frame+40))) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr6))
    (show (rX_bits (.Regidx 0)).run (prepared c.base 6 m6) = .ok 0#64 _ from rfl) rfl
  have r6 : Recorded c (event c.base 6 (some (c.frame+40,8))) m6 m7 := by
    apply h6.recorded
    change event c.base 6 ((m6.regs.get? .x2).map (fun y => (y + (40#64),8))) = _
    rw [ptr6]; rfl
  have ptr7 : m7.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,sp,state,clk,BitVec.add_zero]
  have val7 : m7.regs.get? .x14 = some (c.q.allocation.now) := by
    simp (disch := decide) only [m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,sp,state,clk,BitVec.add_zero]
  let m8 := storeAdvanced p c.base 7 m7 (c.frame+48) (c.q.allocation.now)
  obtain ⟨h7,l8⟩ := l7.store (j:=8) (word:=c.q.allocation.now) (ptr:=c.frame) (a:=c.frame+48) e
    (.Regidx 14) (.Regidx 2) 48 rfl (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) : c.writable (c.frame+48)) (alignWrite e (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) : c.writable (c.frame+48))) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr7))
    (reg14 _ _ ((prepare_read (by decide)).trans val7)) rfl
  have r7 : Recorded c (event c.base 7 (some (c.frame+48,8))) m7 m8 := by
    apply h7.recorded
    change event c.base 7 ((m7.regs.get? .x2).map (fun y => (y + (48#64),8))) = _
    rw [ptr7]; rfl
  have src8 : m8.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m8,m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,sp,state,clk,BitVec.add_zero]
  have ex8 := Observed.RISCV64.execute_addi (prepared c.base 8 m8) _ (.Regidx 2) (.Regidx 11) 40 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src8)) (put11 _ _)
  let m9 := advanceRegister c.base 8 m8 .x11 (c.frame+40)
  obtain ⟨h8,l9⟩ := l8.writeReg (j:=9) e .x11 (c.frame+40) rfl (by decide) rfl ex8
  have r8 : Recorded c (event c.base 8) m8 m9 := h8.recorded rfl
  have src9 : m9.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m9,m8,m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,sp,state,clk,BitVec.add_zero]
  have ex9 := Observed.RISCV64.execute_addi (prepared c.base 9 m9) _ (.Regidx 2) (.Regidx 12) 56 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src9)) (put12 _ _)
  let m10 := advanceRegister c.base 9 m9 .x12 (c.frame+56)
  obtain ⟨h9,l10⟩ := l9.writeReg (j:=10) e .x12 (c.frame+56) rfl (by decide) rfl ex9
  have r9 : Recorded c (event c.base 9) m9 m10 := h9.recorded rfl

  let m11 := enterAlloc c.base m10
  obtain ⟨h10,stable⟩ := transferAlloc e l10
  have r10 : Recorded c (event c.base 10) m10 m11 := h10.recorded rfl
  refine ⟨m11,r5 (r6 (r7 (r8 (r9 (r10 (.done _)))))),stable,⟨read_put _ _ _,?_,?_,?_,?_,?_⟩,?_⟩
  · change (enterAlloc c.base m10).regs.get? .x1 = _
    rw [enterAlloc,read_put_other _ _ _ _ (by decide),read_put,linkAlloc]
  · simp (disch := decide) only [m11,m10,m9,m8,m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,sp,state,clk,BitVec.add_zero]
  · simp (disch := decide) only [m11,m10,m9,m8,m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,sp,state,clk,BitVec.add_zero]
  · simp (disch := decide) only [m11,m10,m9,m8,m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,sp,state,clk,BitVec.add_zero]
  · simp (disch := decide) only [m11,m10,m9,m8,m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,sp,state,clk,BitVec.add_zero]
  · exact storeEq (storeEq m _ _ p) _ _ p

theorem startRun (e : Boundary c p s) :
    ∃ u, SegmentAt c s (startPath c) u ∧ Stable p s u ∧ ConnNew.RISCV64.Boundary c.alloc p u ∧
      u.mem = (setupMem c p s).mem := by
  obtain ⟨t,pre,l,m,sp,st,clk⟩ := prefixRun e
  obtain ⟨u,seg,stable,args,mem⟩ := enter e l m sp st clk
  exact ⟨u,Segment.append pre seg,stable,e.allocEntry u stable args mem,mem⟩

end Libp2p.OnAccepted.RISCV64
