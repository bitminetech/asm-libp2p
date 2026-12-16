import Proofs.StreamProposeRISCV64Encoder
noncomputable section
namespace Libp2p.StreamPropose.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

open StreamQueue (Bytes Clear)

theorem middle (e : Boundary c p s) (h : Encoded c p s t) :
    ∃ z, Segment c.base c.caller t (middleTrace c) z ∧ Stable p s z ∧ GossipArgs c p s z := by
  let m12 := t
  obtain ⟨l12,sp,mem,f12,state⟩ := h
  have p12 : m12.regs.get? .x2 = some (c.frame) := sp
  have ok12 : c.readable (c.frame+16) 8 := ⟨rfl,(.inl (.inr (.inl rfl)))⟩
  let m13 := advanceRegister c.base 12 m12 .x10 (c.state)
  obtain ⟨h12,l13⟩ := l12.load (j:=13) (ptr:=c.frame) (a:=c.frame+16) (word:=c.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok12 (e.access _ (.inl ok12)).1 rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p12)) state put10 rfl (by decide) rfl
  have r12 : Recorded c (event c.base 12 (some (c.frame+16,8))) m12 m13 := by
    apply h12.recorded
    change event c.base 12 ((m12.regs.get? .x2).map (fun x => (x + (16#64),8))) = _
    rw [p12]; rfl
  have add13 := Observed.RISCV64.execute_addi (prepared c.base 13 m13) _
    (.Regidx 0) (.Regidx 5) (15) (0) rfl (put5 _ _)
  let m14 := advanceRegister c.base 13 m13 .x5 (15)
  obtain ⟨h13,l14⟩ := l13.writeReg (j:=14) e .x5 (15) rfl (by decide) rfl add13
  have r13 : Recorded c (event c.base 13) m13 m14 := h13.recorded rfl
  have v14 : m14.regs.get? .x5 = some (15) := advance_known _ _ _ _ _ (by decide)
  have p14 : m14.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m14,m13,advance_other,store_other,advance_known,m12,sp]
  have ok14 : c.writable (c.frame+32) := (.inr (.inr (.inr (.inl rfl))))
  let m15 := storeAdvanced p c.base 14 m14 (c.frame+32) (15)
  obtain ⟨h14,st15⟩ := l14.store (ptr:=c.frame) (a:=c.frame+32) (word:=15) e
    (.Regidx 5) (.Regidx 2) 32 rfl ok14 (e.access _ (.inr ok14)).1 rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p14)) (reg5 _ _ ((prepare_read (by decide)).trans v14))
  have f15 : Frame p c.localBytes s m15 :=
    f12.trans (stackFrame (v:=15) e ok14 m14)
  have l15 : Live c p s m15 15 :=
    ⟨st15,f15.loaded e (fun _ h => .inl h),(read_put _ _ _).trans (congrArg some (pc_next c.base 14 15 rfl))⟩
  have r14 : Recorded c (event c.base 14 (some (c.frame+32,8))) m14 m15 := by
    apply h14.recorded
    change event c.base 14 ((m14.regs.get? .x2).map (fun x => (x + 32#64,8))) = _
    rw [p14]; rfl
  have a15 : m15.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m15,advance_other,store_other,advance_known,p14]
  have add15 := Observed.RISCV64.execute_addi (prepared c.base 15 m15) _
    (.Regidx 2) (.Regidx 11) (24) (c.frame) (read_x2 _ _ ((prepare_read (by decide)).trans a15)) (put11 _ _)
  let m16 := advanceRegister c.base 15 m15 .x11 (c.frame+24)
  obtain ⟨h15,l16⟩ := l15.writeReg (j:=16) e .x11 (c.frame+24) rfl (by decide) rfl add15
  have r15 : Recorded c (event c.base 15) m15 m16 := h15.recorded rfl
  have a16 : m16.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m16,m15,advance_other,store_other,advance_known,p14]
  have add16 := Observed.RISCV64.execute_addi (prepared c.base 16 m16) _
    (.Regidx 2) (.Regidx 12) (40) (c.frame) (read_x2 _ _ ((prepare_read (by decide)).trans a16)) (put12 _ _)
  let m17 := advanceRegister c.base 16 m16 .x12 (c.frame+40)
  obtain ⟨h16,l17⟩ := l16.writeReg (j:=17) e .x12 (c.frame+40) rfl (by decide) rfl add16
  have r16 : Recorded c (event c.base 16) m16 m17 := h16.recorded rfl
  have next : sequentialTarget c.base 17 = c.gossip.caller := by
    change c.base + 68#64 + 4#64 = c.base + 72#64
    rw [BitVec.add_assoc]; rfl
  have dest : sitePC c.base 17 + (204#21).signExtend 64 = c.gossip.base := by
    change c.base + 68#64 + (204#64) = c.base + 272#64
    rw [BitVec.add_assoc]; rfl
  let final := jumped c.base 17 m17 c.gossip.caller c.gossip.base
  obtain ⟨h17,st,pc,lr⟩ := l17.call e (204) _ _ rfl next dest e.gossipEven
  have r17 : Recorded c (event c.base 17) m17 final := h17.recorded rfl
  have finalMem : final.mem = (packed c p s).mem := storeEq (show m14.mem = (encoded c p s).mem from mem)
  refine ⟨final, r12 ( r13 ( r14 ( r15 ( r16 ( r17 ( .done _)))))),st,pc,lr,?_,?_,?_,?_,finalMem⟩
  all_goals simp (disch := decide) only [final,m17,m16,m15,m14,m13,m12,advance_known,jumped_read,advance_other,store_other,sp]
end Libp2p.StreamPropose.RISCV64
