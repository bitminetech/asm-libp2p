import Models.ConnTeardownRISCV64Events
import Proofs.ConnTeardownRISCV64Scratch
noncomputable section

namespace Libp2p.ConnTeardown.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
theorem afterUpYes (e : Boundary c p s) (h : At c p s t (c.base+572)) :
    ∃ u, Segment c.base c.caller t (afterUpEvents c) u ∧ At c p s u (c.base+776) ∧
      (view p u) = (view p t) := by
  let m143 := t
  have l143 : Live c p s m143 143 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  let m194 := redirect c.base 143 194 m143
  obtain ⟨h143,l194⟩ := stepJump (j:=194) e l143 204 rfl rfl
  have r143 : Recorded c (event c.base 143) m143 m194 := h143.recorded rfl
  refine ⟨m194,(r143 (.done _)),⟨⟨l194.stable,h.frame,h.saved⟩,l194.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m194,m143,advance_known,advance_other,store_other,redirected,proceeded,h.stack]

theorem afterDownYes (e : Boundary c p s) (h : At c p s t (c.base+652)) :
    ∃ u, Segment c.base c.caller t (afterDownEvents c) u ∧ At c p s u (c.base+776) ∧
      (view p u) = (view p t) := by
  let m163 := t
  have l163 : Live c p s m163 163 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  let m194 := redirect c.base 163 194 m163
  obtain ⟨h163,l194⟩ := stepJump (j:=194) e l163 124 rfl rfl
  have r163 : Recorded c (event c.base 163) m163 m194 := h163.recorded rfl
  refine ⟨m194,(r163 (.done _)),⟨⟨l194.stable,h.frame,h.saved⟩,l194.pc,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [m194,m163,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


end Libp2p.ConnTeardown.RISCV64
