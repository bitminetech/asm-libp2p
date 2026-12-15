import Proofs.QuicConfigRISCV64Finish
import Proofs.ShellSizeRISCV64Steps
noncomputable section
namespace Libp2p.QuicConfig.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



theorem group0 (e : Boundary c p s) (r : Ready c p s t 0 0) :
    ∃ u, Segment c.base c.caller t [event c.base 0,
      event c.base 1 (some (c.dst+0,8))] u ∧ Ready c p s u 2 1 := by
  let t0 := t
  have l0 := r.live
  let m0 := prepared c.base 0 t0
  have ex0 := Observed.RISCV64.execute_addi m0 _ (.Regidx 0) (.Regidx 13) 192 0 rfl (put13 m0 _)
  let t1 := advanceRegister c.base 0 t0 .x13 (192#64)
  obtain ⟨h0,l1⟩ := l0.writeReg (j:=1) e .x13 (192#64) rfl (by decide) rfl ex0
  have edge0 : Recorded c (event c.base 0) t0 t1 := h0.recorded rfl
  have k11at1 : t1.regs.get? .x11 = some (c.dst) := by
    simp (disch := decide) only [t1,advance_other,store_other]
    exact r.out
  let t2 := storeAdvanced p c.base 1 t1 (c.dst+0) (field c.q 0)
  obtain ⟨h1,l2⟩ := l1.store (j:=2) (ptr:=c.dst) (a:=c.dst+0) (word:=field c.q 0) e
    (.Regidx 13) (.Regidx 11) 0 rfl ⟨0,by decide,rfl⟩ (aligned_offset _ 0 e.outAligned (by decide)) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans k11at1)) (reg13 _ _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))) rfl
  have edge1 : Recorded c (event c.base 1 (some (c.dst+0,8))) t1 t2 := by
    apply h1.recorded
    change event c.base 1 ((t1.regs.get? .x11).map (fun x => (x + 0#64,8))) = _
    rw [k11at1]
    rfl
  have mem := storeEq (t:=t1) r.mem (c.dst+0) (field c.q 0) p
  refine ⟨t2,?_,l2,?_,?_,mem⟩
  · exact edge0 (edge1 (.done _))
  · simp (disch := decide) only [t2,t1,advance_other,store_other]
    exact r.st
  · simp (disch := decide) only [t2,t1,advance_other,store_other]
    exact r.out

theorem group1 (e : Boundary c p s) (r : Ready c p s t 2 1) :
    ∃ u, Segment c.base c.caller t [event c.base 2,
      event c.base 3 (some (c.dst+8,8))] u ∧ Ready c p s u 4 2 := by
  let t2 := t
  have l2 := r.live
  let m2 := prepared c.base 2 t2
  have ex2 := Observed.RISCV64.execute_addi m2 _ (.Regidx 0) (.Regidx 13) 1 0 rfl (put13 m2 _)
  let t3 := advanceRegister c.base 2 t2 .x13 (1#64)
  obtain ⟨h2,l3⟩ := l2.writeReg (j:=3) e .x13 (1#64) rfl (by decide) rfl ex2
  have edge2 : Recorded c (event c.base 2) t2 t3 := h2.recorded rfl
  have k11at3 : t3.regs.get? .x11 = some (c.dst) := by
    simp (disch := decide) only [t3,advance_other,store_other]
    exact r.out
  let t4 := storeAdvanced p c.base 3 t3 (c.dst+8) (field c.q 1)
  obtain ⟨h3,l4⟩ := l3.store (j:=4) (ptr:=c.dst) (a:=c.dst+8) (word:=field c.q 1) e
    (.Regidx 13) (.Regidx 11) 8 rfl ⟨1,by decide,rfl⟩ (aligned_offset _ 8 e.outAligned (by decide)) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans k11at3)) (reg13 _ _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))) rfl
  have edge3 : Recorded c (event c.base 3 (some (c.dst+8,8))) t3 t4 := by
    apply h3.recorded
    change event c.base 3 ((t3.regs.get? .x11).map (fun x => (x + 8#64,8))) = _
    rw [k11at3]
    rfl
  have mem := storeEq (t:=t3) r.mem (c.dst+8) (field c.q 1) p
  refine ⟨t4,?_,l4,?_,?_,mem⟩
  · exact edge2 (edge3 (.done _))
  · simp (disch := decide) only [t4,t3,advance_other,store_other]
    exact r.st
  · simp (disch := decide) only [t4,t3,advance_other,store_other]
    exact r.out

theorem group2 (e : Boundary c p s) (r : Ready c p s t 4 2) :
    ∃ u, Segment c.base c.caller t [event c.base 4 (some (c.state+8,8)),
      event c.base 5 (some (c.dst+16,8))] u ∧ Ready c p s u 6 3 := by
  let t4 := t
  have l4 := r.live
  have v := readStage e 2 (by decide) 8 (by decide) (by decide)
  rw [← sameRead p r.mem] at v
  let t5 := advanceRegister c.base 4 t4 .x13 (c.q 8)
  obtain ⟨h4,l5⟩ := l4.load (j:=5) (ptr:=c.state) (a:=c.state+8) (word:=c.q 8) e
    (.Regidx 10) (.Regidx 13) 8 .x13 id rfl ⟨rfl,.inl ⟨8,by decide,by decide,rfl⟩⟩
    (aligned_offset _ 8 e.stateAligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans r.st)) v put13 rfl (by decide) rfl
  have edge4 : Recorded c (event c.base 4 (some (c.state+8,8))) t4 t5 := by
    apply h4.recorded
    change event c.base 4 ((t4.regs.get? .x10).map (fun x => (x + 8#64,8))) = _
    rw [r.st]
    rfl
  have k11at5 : t5.regs.get? .x11 = some (c.dst) := by
    simp (disch := decide) only [t5,advance_other,store_other]
    exact r.out
  let t6 := storeAdvanced p c.base 5 t5 (c.dst+16) (field c.q 2)
  obtain ⟨h5,l6⟩ := l5.store (j:=6) (ptr:=c.dst) (a:=c.dst+16) (word:=field c.q 2) e
    (.Regidx 13) (.Regidx 11) 16 rfl ⟨2,by decide,rfl⟩ (aligned_offset _ 16 e.outAligned (by decide)) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans k11at5)) (reg13 _ _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))) rfl
  have edge5 : Recorded c (event c.base 5 (some (c.dst+16,8))) t5 t6 := by
    apply h5.recorded
    change event c.base 5 ((t5.regs.get? .x11).map (fun x => (x + 16#64,8))) = _
    rw [k11at5]
    rfl
  have mem := storeEq (t:=t5) r.mem (c.dst+16) (field c.q 2) p
  refine ⟨t6,?_,l6,?_,?_,mem⟩
  · exact edge4 (edge5 (.done _))
  · simp (disch := decide) only [t6,t5,advance_other,store_other]
    exact r.st
  · simp (disch := decide) only [t6,t5,advance_other,store_other]
    exact r.out

theorem group3 (e : Boundary c p s) (r : Ready c p s t 6 3) :
    ∃ u, Segment c.base c.caller t [event c.base 6 (some (c.state+16,8)),
      event c.base 7 (some (c.dst+24,8))] u ∧ Ready c p s u 8 4 := by
  let t6 := t
  have l6 := r.live
  have v := readStage e 3 (by decide) 16 (by decide) (by decide)
  rw [← sameRead p r.mem] at v
  let t7 := advanceRegister c.base 6 t6 .x13 (c.q 16)
  obtain ⟨h6,l7⟩ := l6.load (j:=7) (ptr:=c.state) (a:=c.state+16) (word:=c.q 16) e
    (.Regidx 10) (.Regidx 13) 16 .x13 id rfl ⟨rfl,.inl ⟨16,by decide,by decide,rfl⟩⟩
    (aligned_offset _ 16 e.stateAligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans r.st)) v put13 rfl (by decide) rfl
  have edge6 : Recorded c (event c.base 6 (some (c.state+16,8))) t6 t7 := by
    apply h6.recorded
    change event c.base 6 ((t6.regs.get? .x10).map (fun x => (x + 16#64,8))) = _
    rw [r.st]
    rfl
  have k11at7 : t7.regs.get? .x11 = some (c.dst) := by
    simp (disch := decide) only [t7,advance_other,store_other]
    exact r.out
  let t8 := storeAdvanced p c.base 7 t7 (c.dst+24) (field c.q 3)
  obtain ⟨h7,l8⟩ := l7.store (j:=8) (ptr:=c.dst) (a:=c.dst+24) (word:=field c.q 3) e
    (.Regidx 13) (.Regidx 11) 24 rfl ⟨3,by decide,rfl⟩ (aligned_offset _ 24 e.outAligned (by decide)) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans k11at7)) (reg13 _ _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))) rfl
  have edge7 : Recorded c (event c.base 7 (some (c.dst+24,8))) t7 t8 := by
    apply h7.recorded
    change event c.base 7 ((t7.regs.get? .x11).map (fun x => (x + 24#64,8))) = _
    rw [k11at7]
    rfl
  have mem := storeEq (t:=t7) r.mem (c.dst+24) (field c.q 3) p
  refine ⟨t8,?_,l8,?_,?_,mem⟩
  · exact edge6 (edge7 (.done _))
  · simp (disch := decide) only [t8,t7,advance_other,store_other]
    exact r.st
  · simp (disch := decide) only [t8,t7,advance_other,store_other]
    exact r.out

end Libp2p.QuicConfig.RISCV64
