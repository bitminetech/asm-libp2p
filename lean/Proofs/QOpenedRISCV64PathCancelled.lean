import Proofs.QOpenedRISCV64Ranges
noncomputable section
namespace Libp2p.QOpened.RISCV64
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

open SeenFind (AtByte)

variable {m n h : Machine}


theorem stepCancelled (e : Boundary c p s)  (l42 : Live c p s t 42) (mem : t.mem = m.mem)
    (k2 : t.regs.get? .x2 = some (c.frame)) :
    ∃ u, Segment c.base c.caller t (cancelledPath c) u ∧ Live c p s u 76 ∧
      u.mem = m.mem ∧ u.regs.get? .x2 = some (c.frame) := by
  let m42 := t
  let m43 := redirect c.base 42 76 m42
  obtain ⟨h42,l43⟩ := jump42 e l42
  have r42 : Recorded c (event c.base 42) m42 m43 := h42.recorded rfl
  refine ⟨m43,r42 (.done _),l43,mem,?_⟩
  · simp (disch := decide) only [m43,m42,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,BitVec.add_zero] <;> rfl

end Libp2p.QOpened.RISCV64
