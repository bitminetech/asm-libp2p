import Proofs.PeerIdProtoRISCV64Decode0
import Proofs.PeerIdProtoRISCV64Decode1
import Proofs.PeerIdProtoRISCV64Decode2
import Proofs.PeerIdProtoRISCV64Decode3
import Models.PeerIdProtoRISCV64Trace

noncomputable section
namespace Libp2p.PeerIdProto.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open LeanRV64D LeanRV64D.Functions
open VarintLength.RISCV64 (Encoding Site)
open MplexHeader.RISCV64 (jumpOffset jumpWord)

set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

theorem decoded (d : Relocation) (m : Machine) (board : ScalarBoard m) (i : Nat) (hi : i < 31) :
    (site d i).encoding.decode.run m = .ok (site d i).instr m := by
  interval_cases i
  · exact decode0 m board
  · exact decode1 m board
  · exact decode2 m board
  · exact decode3 m board
  · exact decode4 m board
  · exact decode5 m board
  · exact decode6 m board
  · exact decode7 m board
  · exact decode8 m board
  · exact decode9 m board
  · exact decode10 m board
  · exact decode11 m board
  · exact decode12 m board
  · exact decode13 m board
  · exact decode14 m board
  · exact decode15 m board
  · exact decode16 m board
  · exact decode17 m board
  · exact decode18 m board
  · exact decode19 m board
  · exact decode20 m board
  · exact decode21 m board
  · exact decode22 m board
  · exact decode23 m board
  · exact decode24 m board
  · exact decode25 m board
  · exact decode26 m board
  · exact jump_decode m d (run_currentlyEnabled_zicfilp m board.privilege board.security)
  · exact decode28 m board
  · exact decode29 m board
  · exact decode30 m board

theorem project (d : Relocation) (i : Nat) (hi : i < 31) (ne : i ≠ 27) :
    scalarOp (site d i).instr = some (operation d i) ∧ validOperands (operation d i) = true := by
  interval_cases i <;> first | exact ⟨rfl,rfl⟩ | contradiction

end Libp2p.PeerIdProto.RISCV64
