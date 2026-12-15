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



theorem group4 (e : Boundary c p s) (r : Ready c p s t 8 4) :
    ∃ u, Segment c.base c.caller t [event c.base 8 (some (c.state+24,8)),
      event c.base 9 (some (c.dst+32,8))] u ∧ Ready c p s u 10 5 := by
  let t8 := t
  have l8 := r.live
  have v := readStage e 4 (by decide) 24 (by decide) (by decide)
  rw [← sameRead p r.mem] at v
  let t9 := advanceRegister c.base 8 t8 .x13 (c.q 24)
  obtain ⟨h8,l9⟩ := l8.load (j:=9) (ptr:=c.state) (a:=c.state+24) (word:=c.q 24) e
    (.Regidx 10) (.Regidx 13) 24 .x13 id rfl ⟨rfl,.inl ⟨24,by decide,by decide,rfl⟩⟩
    (aligned_offset _ 24 e.stateAligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans r.st)) v put13 rfl (by decide) rfl
  have edge8 : Recorded c (event c.base 8 (some (c.state+24,8))) t8 t9 := by
    apply h8.recorded
    change event c.base 8 ((t8.regs.get? .x10).map (fun x => (x + 24#64,8))) = _
    rw [r.st]
    rfl
  have k11at9 : t9.regs.get? .x11 = some (c.dst) := by
    simp (disch := decide) only [t9,advance_other,store_other]
    exact r.out
  let t10 := storeAdvanced p c.base 9 t9 (c.dst+32) (field c.q 4)
  obtain ⟨h9,l10⟩ := l9.store (j:=10) (ptr:=c.dst) (a:=c.dst+32) (word:=field c.q 4) e
    (.Regidx 13) (.Regidx 11) 32 rfl ⟨4,by decide,rfl⟩ (aligned_offset _ 32 e.outAligned (by decide)) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans k11at9)) (reg13 _ _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))) rfl
  have edge9 : Recorded c (event c.base 9 (some (c.dst+32,8))) t9 t10 := by
    apply h9.recorded
    change event c.base 9 ((t9.regs.get? .x11).map (fun x => (x + 32#64,8))) = _
    rw [k11at9]
    rfl
  have mem := storeEq (t:=t9) r.mem (c.dst+32) (field c.q 4) p
  refine ⟨t10,?_,l10,?_,?_,mem⟩
  · exact edge8 (edge9 (.done _))
  · simp (disch := decide) only [t10,t9,advance_other,store_other]
    exact r.st
  · simp (disch := decide) only [t10,t9,advance_other,store_other]
    exact r.out

theorem group5 (e : Boundary c p s) (r : Ready c p s t 10 5) :
    ∃ u, Segment c.base c.caller t [event c.base 10 (some (c.state+32,8)),
      event c.base 11 (some (c.dst+40,8))] u ∧ Ready c p s u 12 6 := by
  let t10 := t
  have l10 := r.live
  have v := readStage e 5 (by decide) 32 (by decide) (by decide)
  rw [← sameRead p r.mem] at v
  let t11 := advanceRegister c.base 10 t10 .x13 (c.q 32)
  obtain ⟨h10,l11⟩ := l10.load (j:=11) (ptr:=c.state) (a:=c.state+32) (word:=c.q 32) e
    (.Regidx 10) (.Regidx 13) 32 .x13 id rfl ⟨rfl,.inl ⟨32,by decide,by decide,rfl⟩⟩
    (aligned_offset _ 32 e.stateAligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans r.st)) v put13 rfl (by decide) rfl
  have edge10 : Recorded c (event c.base 10 (some (c.state+32,8))) t10 t11 := by
    apply h10.recorded
    change event c.base 10 ((t10.regs.get? .x10).map (fun x => (x + 32#64,8))) = _
    rw [r.st]
    rfl
  have k11at11 : t11.regs.get? .x11 = some (c.dst) := by
    simp (disch := decide) only [t11,advance_other,store_other]
    exact r.out
  let t12 := storeAdvanced p c.base 11 t11 (c.dst+40) (field c.q 5)
  obtain ⟨h11,l12⟩ := l11.store (j:=12) (ptr:=c.dst) (a:=c.dst+40) (word:=field c.q 5) e
    (.Regidx 13) (.Regidx 11) 40 rfl ⟨5,by decide,rfl⟩ (aligned_offset _ 40 e.outAligned (by decide)) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans k11at11)) (reg13 _ _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))) rfl
  have edge11 : Recorded c (event c.base 11 (some (c.dst+40,8))) t11 t12 := by
    apply h11.recorded
    change event c.base 11 ((t11.regs.get? .x11).map (fun x => (x + 40#64,8))) = _
    rw [k11at11]
    rfl
  have mem := storeEq (t:=t11) r.mem (c.dst+40) (field c.q 5) p
  refine ⟨t12,?_,l12,?_,?_,mem⟩
  · exact edge10 (edge11 (.done _))
  · simp (disch := decide) only [t12,t11,advance_other,store_other]
    exact r.st
  · simp (disch := decide) only [t12,t11,advance_other,store_other]
    exact r.out

theorem group6 (e : Boundary c p s) (r : Ready c p s t 12 6) :
    ∃ u, Segment c.base c.caller t [event c.base 12 (some (c.state+40,8)),
      event c.base 13 (some (c.dst+48,8))] u ∧ Ready c p s u 14 7 := by
  let t12 := t
  have l12 := r.live
  have v := readStage e 6 (by decide) 40 (by decide) (by decide)
  rw [← sameRead p r.mem] at v
  let t13 := advanceRegister c.base 12 t12 .x13 (c.q 40)
  obtain ⟨h12,l13⟩ := l12.load (j:=13) (ptr:=c.state) (a:=c.state+40) (word:=c.q 40) e
    (.Regidx 10) (.Regidx 13) 40 .x13 id rfl ⟨rfl,.inl ⟨40,by decide,by decide,rfl⟩⟩
    (aligned_offset _ 40 e.stateAligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans r.st)) v put13 rfl (by decide) rfl
  have edge12 : Recorded c (event c.base 12 (some (c.state+40,8))) t12 t13 := by
    apply h12.recorded
    change event c.base 12 ((t12.regs.get? .x10).map (fun x => (x + 40#64,8))) = _
    rw [r.st]
    rfl
  have k11at13 : t13.regs.get? .x11 = some (c.dst) := by
    simp (disch := decide) only [t13,advance_other,store_other]
    exact r.out
  let t14 := storeAdvanced p c.base 13 t13 (c.dst+48) (field c.q 6)
  obtain ⟨h13,l14⟩ := l13.store (j:=14) (ptr:=c.dst) (a:=c.dst+48) (word:=field c.q 6) e
    (.Regidx 13) (.Regidx 11) 48 rfl ⟨6,by decide,rfl⟩ (aligned_offset _ 48 e.outAligned (by decide)) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans k11at13)) (reg13 _ _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))) rfl
  have edge13 : Recorded c (event c.base 13 (some (c.dst+48,8))) t13 t14 := by
    apply h13.recorded
    change event c.base 13 ((t13.regs.get? .x11).map (fun x => (x + 48#64,8))) = _
    rw [k11at13]
    rfl
  have mem := storeEq (t:=t13) r.mem (c.dst+48) (field c.q 6) p
  refine ⟨t14,?_,l14,?_,?_,mem⟩
  · exact edge12 (edge13 (.done _))
  · simp (disch := decide) only [t14,t13,advance_other,store_other]
    exact r.st
  · simp (disch := decide) only [t14,t13,advance_other,store_other]
    exact r.out

theorem group7 (e : Boundary c p s) (r : Ready c p s t 14 7) :
    ∃ u, Segment c.base c.caller t [event c.base 14 (some (c.state+88,8)),
      event c.base 15 (some (c.dst+56,8))] u ∧ Ready c p s u 16 8 := by
  let t14 := t
  have l14 := r.live
  have v := readStage e 7 (by decide) 88 (by decide) (by decide)
  rw [← sameRead p r.mem] at v
  let t15 := advanceRegister c.base 14 t14 .x13 (c.q 88)
  obtain ⟨h14,l15⟩ := l14.load (j:=15) (ptr:=c.state) (a:=c.state+88) (word:=c.q 88) e
    (.Regidx 10) (.Regidx 13) 88 .x13 id rfl ⟨rfl,.inl ⟨88,by decide,by decide,rfl⟩⟩
    (aligned_offset _ 88 e.stateAligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans r.st)) v put13 rfl (by decide) rfl
  have edge14 : Recorded c (event c.base 14 (some (c.state+88,8))) t14 t15 := by
    apply h14.recorded
    change event c.base 14 ((t14.regs.get? .x10).map (fun x => (x + 88#64,8))) = _
    rw [r.st]
    rfl
  have k11at15 : t15.regs.get? .x11 = some (c.dst) := by
    simp (disch := decide) only [t15,advance_other,store_other]
    exact r.out
  let t16 := storeAdvanced p c.base 15 t15 (c.dst+56) (field c.q 7)
  obtain ⟨h15,l16⟩ := l15.store (j:=16) (ptr:=c.dst) (a:=c.dst+56) (word:=field c.q 7) e
    (.Regidx 13) (.Regidx 11) 56 rfl ⟨7,by decide,rfl⟩ (aligned_offset _ 56 e.outAligned (by decide)) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans k11at15)) (reg13 _ _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))) rfl
  have edge15 : Recorded c (event c.base 15 (some (c.dst+56,8))) t15 t16 := by
    apply h15.recorded
    change event c.base 15 ((t15.regs.get? .x11).map (fun x => (x + 56#64,8))) = _
    rw [k11at15]
    rfl
  have mem := storeEq (t:=t15) r.mem (c.dst+56) (field c.q 7) p
  refine ⟨t16,?_,l16,?_,?_,mem⟩
  · exact edge14 (edge15 (.done _))
  · simp (disch := decide) only [t16,t15,advance_other,store_other]
    exact r.st
  · simp (disch := decide) only [t16,t15,advance_other,store_other]
    exact r.out

end Libp2p.QuicConfig.RISCV64
