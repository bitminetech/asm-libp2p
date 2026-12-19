import Proofs.ScoreMeshLeaveRISCV64Stage

noncomputable section
namespace Libp2p.ScoreMeshLeave.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 put28)

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

variable {c : Call} {p : Mapping} {s t u : Machine} {i j : Fin 159}
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 18000000

def writeBackTrace (c : Call) : List Observation :=
  [event c.base 151 (some (c.cell+40,8)), event c.base 152]

theorem writeBack (e : Boundary c p s) {v : Word} {m : Machine} {f : Controls}
    (h : At c p s t 151 m f)
    (a10 : t.regs.get? .x10 = some (c.cell))
    (a13 : t.regs.get? .x13 = some (v)) :
    ∃ u, Segment c.base c.caller t (writeBackTrace c) u ∧
      At c p s u 155 (storeWord p m (c.cell+40) (v)) f := by
  obtain ⟨l151,sp,mem,ctl⟩ := h
  let m151 := t
  have p151_10 : m151.regs.get? .x10 = some (c.cell) := by
    simp (disch := decide) only [m151,advance_known,advance_other,store_other,redirected,proceeded,sp,a10,a13]
  have p151_13 : m151.regs.get? .x13 = some (v) := by
    simp (disch := decide) only [m151,advance_known,advance_other,store_other,redirected,proceeded,sp,a10,a13]
  have ok151 : c.writable (c.cell+40) := .inr rfl
  let m152 := storeAdvanced p c.base 151 m151 (c.cell+40) (v)
  obtain ⟨h151,l152⟩ := l151.store (j:=152) (ptr:=c.cell) (a:=c.cell+40) (word:=v) e
    (.Regidx 13) (.Regidx 10) 40 rfl ok151 (alignWrite e ok151) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans p151_10)) (reg13 _ _ ((prepare_read (by decide)).trans p151_13)) rfl
  have r151 : Recorded c (event c.base 151 (some (c.cell+40,8))) m151 m152 := by
    apply h151.recorded
    change event c.base 151 ((m151.regs.get? .x10).map fun a => (a+40#64,8)) = _
    rw [p151_10]; rfl
  let m155 := redirect c.base 152 155 m152
  obtain ⟨h152,l155⟩ := stepJump (j:=155) e l152 12 rfl rfl
  have r152 : Recorded c (event c.base 152) m152 m155 := h152.recorded rfl
  refine ⟨m155,r151 (r152 (.done _)),⟨l155,?_,(storeEq mem (c.cell+40) (v) p),?_⟩⟩
  all_goals simp (disch := decide) only [controls,m155,m152,m151,advance_known,advance_other,store_other,redirected,proceeded,sp,a10,a13] <;> first | exact ctl | rfl

end Libp2p.ScoreMeshLeave.RISCV64
