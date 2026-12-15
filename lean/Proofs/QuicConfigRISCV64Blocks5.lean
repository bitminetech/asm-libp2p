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



theorem group20 (e : Boundary c p s) (r : Ready c p s t 44 20) :
    ∃ u, Segment c.base c.caller t [event c.base 44 (some (c.dst+160,8))] u ∧ Ready c p s u 45 21 := by
  let t44 := t
  have l44 := r.live
  let t45 := storeAdvanced p c.base 44 t44 (c.dst+160) (field c.q 20)
  obtain ⟨h44,l45⟩ := l44.store (j:=45) (ptr:=c.dst) (a:=c.dst+160) (word:=field c.q 20) e
    (.Regidx 0) (.Regidx 11) 160 rfl ⟨20,by decide,rfl⟩ (aligned_offset _ 160 e.outAligned (by decide)) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans r.out)) rfl rfl
  have edge44 : Recorded c (event c.base 44 (some (c.dst+160,8))) t44 t45 := by
    apply h44.recorded
    change event c.base 44 ((t44.regs.get? .x11).map (fun x => (x + 160#64,8))) = _
    rw [r.out]
    rfl
  have mem := storeEq (t:=t44) r.mem (c.dst+160) (field c.q 20) p
  refine ⟨t45,?_,l45,?_,?_,mem⟩
  · exact edge44 (.done _)
  · simp (disch := decide) only [t45,advance_other,store_other]
    exact r.st
  · simp (disch := decide) only [t45,advance_other,store_other]
    exact r.out

theorem group21 (e : Boundary c p s) (r : Ready c p s t 45 21) :
    ∃ u, Segment c.base c.caller t [event c.base 45 (some (c.dst+168,8))] u ∧ Ready c p s u 46 22 := by
  let t45 := t
  have l45 := r.live
  let t46 := storeAdvanced p c.base 45 t45 (c.dst+168) (field c.q 21)
  obtain ⟨h45,l46⟩ := l45.store (j:=46) (ptr:=c.dst) (a:=c.dst+168) (word:=field c.q 21) e
    (.Regidx 0) (.Regidx 11) 168 rfl ⟨21,by decide,rfl⟩ (aligned_offset _ 168 e.outAligned (by decide)) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans r.out)) rfl rfl
  have edge45 : Recorded c (event c.base 45 (some (c.dst+168,8))) t45 t46 := by
    apply h45.recorded
    change event c.base 45 ((t45.regs.get? .x11).map (fun x => (x + 168#64,8))) = _
    rw [r.out]
    rfl
  have mem := storeEq (t:=t45) r.mem (c.dst+168) (field c.q 21) p
  refine ⟨t46,?_,l46,?_,?_,mem⟩
  · exact edge45 (.done _)
  · simp (disch := decide) only [t46,advance_other,store_other]
    exact r.st
  · simp (disch := decide) only [t46,advance_other,store_other]
    exact r.out

theorem group22 (e : Boundary c p s) (r : Ready c p s t 46 22) :
    ∃ u, Segment c.base c.caller t [event c.base 46 (some (c.dst+176,8))] u ∧ Ready c p s u 47 23 := by
  let t46 := t
  have l46 := r.live
  let t47 := storeAdvanced p c.base 46 t46 (c.dst+176) (field c.q 22)
  obtain ⟨h46,l47⟩ := l46.store (j:=47) (ptr:=c.dst) (a:=c.dst+176) (word:=field c.q 22) e
    (.Regidx 0) (.Regidx 11) 176 rfl ⟨22,by decide,rfl⟩ (aligned_offset _ 176 e.outAligned (by decide)) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans r.out)) rfl rfl
  have edge46 : Recorded c (event c.base 46 (some (c.dst+176,8))) t46 t47 := by
    apply h46.recorded
    change event c.base 46 ((t46.regs.get? .x11).map (fun x => (x + 176#64,8))) = _
    rw [r.out]
    rfl
  have mem := storeEq (t:=t46) r.mem (c.dst+176) (field c.q 22) p
  refine ⟨t47,?_,l47,?_,?_,mem⟩
  · exact edge46 (.done _)
  · simp (disch := decide) only [t47,advance_other,store_other]
    exact r.st
  · simp (disch := decide) only [t47,advance_other,store_other]
    exact r.out

theorem group23 (e : Boundary c p s) (r : Ready c p s t 47 23) :
    ∃ u, Segment c.base c.caller t [event c.base 47 (some (c.dst+184,8))] u ∧ Ready c p s u 48 24 := by
  let t47 := t
  have l47 := r.live
  let t48 := storeAdvanced p c.base 47 t47 (c.dst+184) (field c.q 23)
  obtain ⟨h47,l48⟩ := l47.store (j:=48) (ptr:=c.dst) (a:=c.dst+184) (word:=field c.q 23) e
    (.Regidx 0) (.Regidx 11) 184 rfl ⟨23,by decide,rfl⟩ (aligned_offset _ 184 e.outAligned (by decide)) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans r.out)) rfl rfl
  have edge47 : Recorded c (event c.base 47 (some (c.dst+184,8))) t47 t48 := by
    apply h47.recorded
    change event c.base 47 ((t47.regs.get? .x11).map (fun x => (x + 184#64,8))) = _
    rw [r.out]
    rfl
  have mem := storeEq (t:=t47) r.mem (c.dst+184) (field c.q 23) p
  refine ⟨t48,?_,l48,?_,?_,mem⟩
  · exact edge47 (.done _)
  · simp (disch := decide) only [t48,advance_other,store_other]
    exact r.st
  · simp (disch := decide) only [t48,advance_other,store_other]
    exact r.out

end Libp2p.QuicConfig.RISCV64
