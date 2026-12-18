import Proofs.QuicEmitRISCV64PathWriteCallY
import Proofs.QuicEmitRISCV64PathWriteCallN
noncomputable section
namespace Libp2p.QuicEmit.RISCV64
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


attribute [local instance] stream_handlePlacement
attribute [local instance] qresetPlacement

open SeenFind (AtByte)
variable {m n : Machine} {rs : List Record} {z : Spot}

theorem step_writeCall (e : Boundary c p s) (g : Cursor) (h : Chunk) (xs : List Chunk) :
    Progress c p s ⟨.writeCall h xs,g⟩ := by
  all_goals by_cases limit88 : available c.q g h ≤ g.room - 40
  · exact step_writeCallY e g h xs limit88
  · exact step_writeCallN e g h xs limit88

end Libp2p.QuicEmit.RISCV64
