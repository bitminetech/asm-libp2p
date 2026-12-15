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



theorem group8 (e : Boundary c p s) (r : Ready c p s t 16 8) :
    ∃ u, Segment c.base c.caller t [event c.base 16 (some (c.state+96,8)),
      event c.base 17 (some (c.dst+64,8))] u ∧ Ready c p s u 18 9 := by
  let t16 := t
  have l16 := r.live
  have v := readStage e 8 (by decide) 96 (by decide) (by decide)
  rw [← sameRead p r.mem] at v
  let t17 := advanceRegister c.base 16 t16 .x13 (c.q 96)
  obtain ⟨h16,l17⟩ := l16.load (j:=17) (ptr:=c.state) (a:=c.state+96) (word:=c.q 96) e
    (.Regidx 10) (.Regidx 13) 96 .x13 id rfl ⟨rfl,.inl ⟨96,by decide,by decide,rfl⟩⟩
    (aligned_offset _ 96 e.stateAligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans r.st)) v put13 rfl (by decide) rfl
  have edge16 : Recorded c (event c.base 16 (some (c.state+96,8))) t16 t17 := by
    apply h16.recorded
    change event c.base 16 ((t16.regs.get? .x10).map (fun x => (x + 96#64,8))) = _
    rw [r.st]
    rfl
  have k11at17 : t17.regs.get? .x11 = some (c.dst) := by
    simp (disch := decide) only [t17,advance_other,store_other]
    exact r.out
  let t18 := storeAdvanced p c.base 17 t17 (c.dst+64) (field c.q 8)
  obtain ⟨h17,l18⟩ := l17.store (j:=18) (ptr:=c.dst) (a:=c.dst+64) (word:=field c.q 8) e
    (.Regidx 13) (.Regidx 11) 64 rfl ⟨8,by decide,rfl⟩ (aligned_offset _ 64 e.outAligned (by decide)) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans k11at17)) (reg13 _ _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))) rfl
  have edge17 : Recorded c (event c.base 17 (some (c.dst+64,8))) t17 t18 := by
    apply h17.recorded
    change event c.base 17 ((t17.regs.get? .x11).map (fun x => (x + 64#64,8))) = _
    rw [k11at17]
    rfl
  have mem := storeEq (t:=t17) r.mem (c.dst+64) (field c.q 8) p
  refine ⟨t18,?_,l18,?_,?_,mem⟩
  · exact edge16 (edge17 (.done _))
  · simp (disch := decide) only [t18,t17,advance_other,store_other]
    exact r.st
  · simp (disch := decide) only [t18,t17,advance_other,store_other]
    exact r.out

theorem group9 (e : Boundary c p s) (r : Ready c p s t 18 9) :
    ∃ u, Segment c.base c.caller t [event c.base 18 (some (c.state+712,8)),
      event c.base 19 (some (c.dst+72,8))] u ∧ Ready c p s u 20 10 := by
  let t18 := t
  have l18 := r.live
  have v := readStage e 9 (by decide) 712 (by decide) (by decide)
  rw [← sameRead p r.mem] at v
  let t19 := advanceRegister c.base 18 t18 .x13 (c.q 712)
  obtain ⟨h18,l19⟩ := l18.load (j:=19) (ptr:=c.state) (a:=c.state+712) (word:=c.q 712) e
    (.Regidx 10) (.Regidx 13) 712 .x13 id rfl ⟨rfl,.inl ⟨712,by decide,by decide,rfl⟩⟩
    (aligned_offset _ 712 e.stateAligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans r.st)) v put13 rfl (by decide) rfl
  have edge18 : Recorded c (event c.base 18 (some (c.state+712,8))) t18 t19 := by
    apply h18.recorded
    change event c.base 18 ((t18.regs.get? .x10).map (fun x => (x + 712#64,8))) = _
    rw [r.st]
    rfl
  have k11at19 : t19.regs.get? .x11 = some (c.dst) := by
    simp (disch := decide) only [t19,advance_other,store_other]
    exact r.out
  let t20 := storeAdvanced p c.base 19 t19 (c.dst+72) (field c.q 9)
  obtain ⟨h19,l20⟩ := l19.store (j:=20) (ptr:=c.dst) (a:=c.dst+72) (word:=field c.q 9) e
    (.Regidx 13) (.Regidx 11) 72 rfl ⟨9,by decide,rfl⟩ (aligned_offset _ 72 e.outAligned (by decide)) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans k11at19)) (reg13 _ _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))) rfl
  have edge19 : Recorded c (event c.base 19 (some (c.dst+72,8))) t19 t20 := by
    apply h19.recorded
    change event c.base 19 ((t19.regs.get? .x11).map (fun x => (x + 72#64,8))) = _
    rw [k11at19]
    rfl
  have mem := storeEq (t:=t19) r.mem (c.dst+72) (field c.q 9) p
  refine ⟨t20,?_,l20,?_,?_,mem⟩
  · exact edge18 (edge19 (.done _))
  · simp (disch := decide) only [t20,t19,advance_other,store_other]
    exact r.st
  · simp (disch := decide) only [t20,t19,advance_other,store_other]
    exact r.out

theorem group10 (e : Boundary c p s) (r : Ready c p s t 20 10) :
    ∃ u, Segment c.base c.caller t [event c.base 20 (some (c.state+720,8)),
      event c.base 21 (some (c.dst+80,8))] u ∧ Ready c p s u 22 11 := by
  let t20 := t
  have l20 := r.live
  have v := readStage e 10 (by decide) 720 (by decide) (by decide)
  rw [← sameRead p r.mem] at v
  let t21 := advanceRegister c.base 20 t20 .x13 (c.q 720)
  obtain ⟨h20,l21⟩ := l20.load (j:=21) (ptr:=c.state) (a:=c.state+720) (word:=c.q 720) e
    (.Regidx 10) (.Regidx 13) 720 .x13 id rfl ⟨rfl,.inl ⟨720,by decide,by decide,rfl⟩⟩
    (aligned_offset _ 720 e.stateAligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans r.st)) v put13 rfl (by decide) rfl
  have edge20 : Recorded c (event c.base 20 (some (c.state+720,8))) t20 t21 := by
    apply h20.recorded
    change event c.base 20 ((t20.regs.get? .x10).map (fun x => (x + 720#64,8))) = _
    rw [r.st]
    rfl
  have k11at21 : t21.regs.get? .x11 = some (c.dst) := by
    simp (disch := decide) only [t21,advance_other,store_other]
    exact r.out
  let t22 := storeAdvanced p c.base 21 t21 (c.dst+80) (field c.q 10)
  obtain ⟨h21,l22⟩ := l21.store (j:=22) (ptr:=c.dst) (a:=c.dst+80) (word:=field c.q 10) e
    (.Regidx 13) (.Regidx 11) 80 rfl ⟨10,by decide,rfl⟩ (aligned_offset _ 80 e.outAligned (by decide)) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans k11at21)) (reg13 _ _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))) rfl
  have edge21 : Recorded c (event c.base 21 (some (c.dst+80,8))) t21 t22 := by
    apply h21.recorded
    change event c.base 21 ((t21.regs.get? .x11).map (fun x => (x + 80#64,8))) = _
    rw [k11at21]
    rfl
  have mem := storeEq (t:=t21) r.mem (c.dst+80) (field c.q 10) p
  refine ⟨t22,?_,l22,?_,?_,mem⟩
  · exact edge20 (edge21 (.done _))
  · simp (disch := decide) only [t22,t21,advance_other,store_other]
    exact r.st
  · simp (disch := decide) only [t22,t21,advance_other,store_other]
    exact r.out

theorem group11 (e : Boundary c p s) (r : Ready c p s t 22 11) :
    ∃ u, Segment c.base c.caller t [event c.base 22 (some (c.state+184,8)),
      event c.base 23 (some (c.dst+88,8))] u ∧ Ready c p s u 24 12 := by
  let t22 := t
  have l22 := r.live
  have v := readStage e 11 (by decide) 184 (by decide) (by decide)
  rw [← sameRead p r.mem] at v
  let t23 := advanceRegister c.base 22 t22 .x13 (c.q 184)
  obtain ⟨h22,l23⟩ := l22.load (j:=23) (ptr:=c.state) (a:=c.state+184) (word:=c.q 184) e
    (.Regidx 10) (.Regidx 13) 184 .x13 id rfl ⟨rfl,.inl ⟨184,by decide,by decide,rfl⟩⟩
    (aligned_offset _ 184 e.stateAligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans r.st)) v put13 rfl (by decide) rfl
  have edge22 : Recorded c (event c.base 22 (some (c.state+184,8))) t22 t23 := by
    apply h22.recorded
    change event c.base 22 ((t22.regs.get? .x10).map (fun x => (x + 184#64,8))) = _
    rw [r.st]
    rfl
  have k11at23 : t23.regs.get? .x11 = some (c.dst) := by
    simp (disch := decide) only [t23,advance_other,store_other]
    exact r.out
  let t24 := storeAdvanced p c.base 23 t23 (c.dst+88) (field c.q 11)
  obtain ⟨h23,l24⟩ := l23.store (j:=24) (ptr:=c.dst) (a:=c.dst+88) (word:=field c.q 11) e
    (.Regidx 13) (.Regidx 11) 88 rfl ⟨11,by decide,rfl⟩ (aligned_offset _ 88 e.outAligned (by decide)) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans k11at23)) (reg13 _ _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))) rfl
  have edge23 : Recorded c (event c.base 23 (some (c.dst+88,8))) t23 t24 := by
    apply h23.recorded
    change event c.base 23 ((t23.regs.get? .x11).map (fun x => (x + 88#64,8))) = _
    rw [k11at23]
    rfl
  have mem := storeEq (t:=t23) r.mem (c.dst+88) (field c.q 11) p
  refine ⟨t24,?_,l24,?_,?_,mem⟩
  · exact edge22 (edge23 (.done _))
  · simp (disch := decide) only [t24,t23,advance_other,store_other]
    exact r.st
  · simp (disch := decide) only [t24,t23,advance_other,store_other]
    exact r.out

end Libp2p.QuicConfig.RISCV64
