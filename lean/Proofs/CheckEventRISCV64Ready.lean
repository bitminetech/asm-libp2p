import Proofs.CheckEventRISCV64Enter

noncomputable section
namespace Libp2p.CheckEvent.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open VarintLength.RISCV64 (patchWord)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

variable {x : Machine}

def Ready (c : Call) (p : Mapping) (s x t : Machine) (v : Word) :=
  Live c p s t 284 ∧ t.regs.get? .x2 = some c.frame ∧ t.regs.get? .x10 = some v ∧
  Same c p s t ∧ t.mem = x.mem

open IdxFind.RISCV64 (put10 reg10)
theorem invalid (e : Boundary c p s) (h : AtGate c p s x t .bad) :
    ∃ u, Segment c.base c.caller t (invalidEvents c) u ∧ Ready c p s x u 2 := by
  have l : Live c p s t 278 := ⟨h.fixed.stable,h.fixed.loaded,h.pc⟩
  have ex := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 278 t) _ (.Regidx 0) (.Regidx 10) .ADDI (0#64) 2
    rfl (put10 _ _)
  let m := advanceRegister c.base 278 t .x10 (2#64)
  obtain ⟨a,l'⟩ := l.writeReg (j:=279) e .x10 (2#64) rfl (by decide) rfl ex
  have ra : Recorded c (event c.base 278) t m := a.recorded rfl
  obtain ⟨d,ld⟩ := stepJump (j:=284) e l' 20 rfl rfl
  let u := redirect c.base 279 284 m
  have rd : Recorded c (event c.base 279) m u := d.recorded rfl
  refine ⟨u,ra (rd (.done _)), ld,?_,?_,h.fixed.same,h.fixed.memory⟩
  all_goals simp (disch := decide) only [u,m,redirected,advance_other,advance_known,h.fixed.stack]
  all_goals rfl

theorem accept (e : Boundary c p s) (h : AtGate c p s x t .ok) :
    ∃ u, Segment c.base c.caller t (acceptEvents c) u ∧ Ready c p s x u 0 := by
  have l : Live c p s t 280 := ⟨h.fixed.stable,h.fixed.loaded,h.pc⟩
  have ex := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 280 t) _ (.Regidx 0) (.Regidx 10) .ADDI (0#64) 0
    rfl (put10 _ _)
  let m := advanceRegister c.base 280 t .x10 (0#64)
  obtain ⟨a,l'⟩ := l.writeReg (j:=281) e .x10 (0#64) rfl (by decide) rfl ex
  have ra : Recorded c (event c.base 280) t m := a.recorded rfl
  obtain ⟨d,ld⟩ := stepJump (j:=284) e l' 12 rfl rfl
  let u := redirect c.base 281 284 m
  have rd : Recorded c (event c.base 281) m u := d.recorded rfl
  refine ⟨u,ra (rd (.done _)), ld,?_,?_,h.fixed.same,h.fixed.memory⟩
  all_goals simp (disch := decide) only [u,m,redirected,advance_other,advance_known,h.fixed.stack]
  all_goals rfl


end Libp2p.CheckEvent.RISCV64
