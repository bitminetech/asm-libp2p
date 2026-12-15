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



theorem group12 (e : Boundary c p s) (r : Ready c p s t 24 12) :
    ∃ u, Segment c.base c.caller t [event c.base 24 (some (c.state+728,8)),
      event c.base 25 (some (c.dst+96,8))] u ∧ Ready c p s u 26 13 := by
  let t24 := t
  have l24 := r.live
  have v := readStage e 12 (by decide) 728 (by decide) (by decide)
  rw [← sameRead p r.mem] at v
  let t25 := advanceRegister c.base 24 t24 .x13 (c.q 728)
  obtain ⟨h24,l25⟩ := l24.load (j:=25) (ptr:=c.state) (a:=c.state+728) (word:=c.q 728) e
    (.Regidx 10) (.Regidx 13) 728 .x13 id rfl ⟨rfl,.inl ⟨728,by decide,by decide,rfl⟩⟩
    (aligned_offset _ 728 e.stateAligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans r.st)) v put13 rfl (by decide) rfl
  have edge24 : Recorded c (event c.base 24 (some (c.state+728,8))) t24 t25 := by
    apply h24.recorded
    change event c.base 24 ((t24.regs.get? .x10).map (fun x => (x + 728#64,8))) = _
    rw [r.st]
    rfl
  have k11at25 : t25.regs.get? .x11 = some (c.dst) := by
    simp (disch := decide) only [t25,advance_other,store_other]
    exact r.out
  let t26 := storeAdvanced p c.base 25 t25 (c.dst+96) (field c.q 12)
  obtain ⟨h25,l26⟩ := l25.store (j:=26) (ptr:=c.dst) (a:=c.dst+96) (word:=field c.q 12) e
    (.Regidx 13) (.Regidx 11) 96 rfl ⟨12,by decide,rfl⟩ (aligned_offset _ 96 e.outAligned (by decide)) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans k11at25)) (reg13 _ _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))) rfl
  have edge25 : Recorded c (event c.base 25 (some (c.dst+96,8))) t25 t26 := by
    apply h25.recorded
    change event c.base 25 ((t25.regs.get? .x11).map (fun x => (x + 96#64,8))) = _
    rw [k11at25]
    rfl
  have mem := storeEq (t:=t25) r.mem (c.dst+96) (field c.q 12) p
  refine ⟨t26,?_,l26,?_,?_,mem⟩
  · exact edge24 (edge25 (.done _))
  · simp (disch := decide) only [t26,t25,advance_other,store_other]
    exact r.st
  · simp (disch := decide) only [t26,t25,advance_other,store_other]
    exact r.out

theorem group13 (e : Boundary c p s) (r : Ready c p s t 26 13) :
    ∃ u, Segment c.base c.caller t [event c.base 26 (some (c.state+736,8)),
      event c.base 27 (some (c.dst+104,8))] u ∧ Ready c p s u 28 14 := by
  let t26 := t
  have l26 := r.live
  have v := readStage e 13 (by decide) 736 (by decide) (by decide)
  rw [← sameRead p r.mem] at v
  let t27 := advanceRegister c.base 26 t26 .x13 (c.q 736)
  obtain ⟨h26,l27⟩ := l26.load (j:=27) (ptr:=c.state) (a:=c.state+736) (word:=c.q 736) e
    (.Regidx 10) (.Regidx 13) 736 .x13 id rfl ⟨rfl,.inl ⟨736,by decide,by decide,rfl⟩⟩
    (aligned_offset _ 736 e.stateAligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans r.st)) v put13 rfl (by decide) rfl
  have edge26 : Recorded c (event c.base 26 (some (c.state+736,8))) t26 t27 := by
    apply h26.recorded
    change event c.base 26 ((t26.regs.get? .x10).map (fun x => (x + 736#64,8))) = _
    rw [r.st]
    rfl
  have k11at27 : t27.regs.get? .x11 = some (c.dst) := by
    simp (disch := decide) only [t27,advance_other,store_other]
    exact r.out
  let t28 := storeAdvanced p c.base 27 t27 (c.dst+104) (field c.q 13)
  obtain ⟨h27,l28⟩ := l27.store (j:=28) (ptr:=c.dst) (a:=c.dst+104) (word:=field c.q 13) e
    (.Regidx 13) (.Regidx 11) 104 rfl ⟨13,by decide,rfl⟩ (aligned_offset _ 104 e.outAligned (by decide)) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans k11at27)) (reg13 _ _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))) rfl
  have edge27 : Recorded c (event c.base 27 (some (c.dst+104,8))) t27 t28 := by
    apply h27.recorded
    change event c.base 27 ((t27.regs.get? .x11).map (fun x => (x + 104#64,8))) = _
    rw [k11at27]
    rfl
  have mem := storeEq (t:=t27) r.mem (c.dst+104) (field c.q 13) p
  refine ⟨t28,?_,l28,?_,?_,mem⟩
  · exact edge26 (edge27 (.done _))
  · simp (disch := decide) only [t28,t27,advance_other,store_other]
    exact r.st
  · simp (disch := decide) only [t28,t27,advance_other,store_other]
    exact r.out

theorem group14 (e : Boundary c p s) (r : Ready c p s t 28 14) :
    ∃ u, Segment c.base c.caller t [event c.base 28 (some (c.state+744,8)),
      event c.base 29 (some (c.dst+112,8))] u ∧ Ready c p s u 30 15 := by
  let t28 := t
  have l28 := r.live
  have v := readStage e 14 (by decide) 744 (by decide) (by decide)
  rw [← sameRead p r.mem] at v
  let t29 := advanceRegister c.base 28 t28 .x13 (c.q 744)
  obtain ⟨h28,l29⟩ := l28.load (j:=29) (ptr:=c.state) (a:=c.state+744) (word:=c.q 744) e
    (.Regidx 10) (.Regidx 13) 744 .x13 id rfl ⟨rfl,.inl ⟨744,by decide,by decide,rfl⟩⟩
    (aligned_offset _ 744 e.stateAligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans r.st)) v put13 rfl (by decide) rfl
  have edge28 : Recorded c (event c.base 28 (some (c.state+744,8))) t28 t29 := by
    apply h28.recorded
    change event c.base 28 ((t28.regs.get? .x10).map (fun x => (x + 744#64,8))) = _
    rw [r.st]
    rfl
  have k11at29 : t29.regs.get? .x11 = some (c.dst) := by
    simp (disch := decide) only [t29,advance_other,store_other]
    exact r.out
  let t30 := storeAdvanced p c.base 29 t29 (c.dst+112) (field c.q 14)
  obtain ⟨h29,l30⟩ := l29.store (j:=30) (ptr:=c.dst) (a:=c.dst+112) (word:=field c.q 14) e
    (.Regidx 13) (.Regidx 11) 112 rfl ⟨14,by decide,rfl⟩ (aligned_offset _ 112 e.outAligned (by decide)) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans k11at29)) (reg13 _ _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))) rfl
  have edge29 : Recorded c (event c.base 29 (some (c.dst+112,8))) t29 t30 := by
    apply h29.recorded
    change event c.base 29 ((t29.regs.get? .x11).map (fun x => (x + 112#64,8))) = _
    rw [k11at29]
    rfl
  have mem := storeEq (t:=t29) r.mem (c.dst+112) (field c.q 14) p
  refine ⟨t30,?_,l30,?_,?_,mem⟩
  · exact edge28 (edge29 (.done _))
  · simp (disch := decide) only [t30,t29,advance_other,store_other]
    exact r.st
  · simp (disch := decide) only [t30,t29,advance_other,store_other]
    exact r.out

theorem group15 (e : Boundary c p s) (r : Ready c p s t 30 15) :
    ∃ u, Segment c.base c.caller t [event c.base 30 (some (c.state+752,8)),
      event c.base 31 (some (c.dst+120,8))] u ∧ Ready c p s u 32 16 := by
  let t30 := t
  have l30 := r.live
  have v := readStage e 15 (by decide) 752 (by decide) (by decide)
  rw [← sameRead p r.mem] at v
  let t31 := advanceRegister c.base 30 t30 .x13 (c.q 752)
  obtain ⟨h30,l31⟩ := l30.load (j:=31) (ptr:=c.state) (a:=c.state+752) (word:=c.q 752) e
    (.Regidx 10) (.Regidx 13) 752 .x13 id rfl ⟨rfl,.inl ⟨752,by decide,by decide,rfl⟩⟩
    (aligned_offset _ 752 e.stateAligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans r.st)) v put13 rfl (by decide) rfl
  have edge30 : Recorded c (event c.base 30 (some (c.state+752,8))) t30 t31 := by
    apply h30.recorded
    change event c.base 30 ((t30.regs.get? .x10).map (fun x => (x + 752#64,8))) = _
    rw [r.st]
    rfl
  have k11at31 : t31.regs.get? .x11 = some (c.dst) := by
    simp (disch := decide) only [t31,advance_other,store_other]
    exact r.out
  let t32 := storeAdvanced p c.base 31 t31 (c.dst+120) (field c.q 15)
  obtain ⟨h31,l32⟩ := l31.store (j:=32) (ptr:=c.dst) (a:=c.dst+120) (word:=field c.q 15) e
    (.Regidx 13) (.Regidx 11) 120 rfl ⟨15,by decide,rfl⟩ (aligned_offset _ 120 e.outAligned (by decide)) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans k11at31)) (reg13 _ _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))) rfl
  have edge31 : Recorded c (event c.base 31 (some (c.dst+120,8))) t31 t32 := by
    apply h31.recorded
    change event c.base 31 ((t31.regs.get? .x11).map (fun x => (x + 120#64,8))) = _
    rw [k11at31]
    rfl
  have mem := storeEq (t:=t31) r.mem (c.dst+120) (field c.q 15) p
  refine ⟨t32,?_,l32,?_,?_,mem⟩
  · exact edge30 (edge31 (.done _))
  · simp (disch := decide) only [t32,t31,advance_other,store_other]
    exact r.st
  · simp (disch := decide) only [t32,t31,advance_other,store_other]
    exact r.out

end Libp2p.QuicConfig.RISCV64
