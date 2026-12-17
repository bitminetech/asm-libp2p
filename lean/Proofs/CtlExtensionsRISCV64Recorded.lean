import Proofs.IdxFindRISCV64Ops
import Proofs.CtlExtensionsRISCV64Ops

noncomputable section
namespace Libp2p.CtlExtensions.RISCV64
open PbNext (Word word Byte source byteAt Fits Valid Stage Block Label Step Path Response empty invalid scalarResult addByte)
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


def Recorded (c : Call) (o : Observation) (t u : Machine) : Prop :=
  ∀ {es v}, Segment c.base c.caller u es v → Segment c.base c.caller t (o::es) v

theorem Edge.recorded {i : Fin 95} {data : Option (Address × Nat)}
    (h : Edge c i t u) (obs : observe c.base (siteAt i) t = event c.base i data) :
    Recorded c (event c.base i data) t u := by
  rw [← obs]
  exact h


theorem Segment.append {b stop : Address} {xs ys : List Observation}
    (l : Segment b stop s xs t) (r : Segment b stop t ys u) : Segment b stop s (xs ++ ys) u := by
  induction l with
  | done => exact r
  | next i a b c d e f _ ih => exact .next i a b c d e f (ih r)

end Libp2p.CtlExtensions.RISCV64
