import Proofs.PeerIdProtoRISCV64Branch

noncomputable section
namespace Libp2p.PeerIdProto.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open LeanRV64D LeanRV64D.Functions
open VarintLength.RISCV64 (Encoding Site)
open MplexHeader.RISCV64 (jumpOffset jumpWord)
set_option maxRecDepth 50000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem decode20 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.base 0x0200006f)).run m = .ok (.JAL (32, regidx.Regidx 0)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

theorem decode21 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.base 0x02000293)).run m = .ok (.ITYPE (32, regidx.Regidx 0, regidx.Regidx 5, .ADDI)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

theorem decode22 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.base 0x00829293)).run m = .ok (.SHIFTIOP (8, regidx.Regidx 5, regidx.Regidx 5, .SLLI)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

theorem decode23 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.base 0x01228293)).run m = .ok (.ITYPE (18, regidx.Regidx 5, regidx.Regidx 5, .ADDI)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

theorem decode24 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.base 0x03029293)).run m = .ok (.SHIFTIOP (48, regidx.Regidx 5, regidx.Regidx 5, .SLLI)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

theorem decode25 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.base 0x0055b023)).run m = .ok (.STORE (0, regidx.Regidx 5, regidx.Regidx 11, 8)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

theorem decode26 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.base 0x00858593)).run m = .ok (.ITYPE (8, regidx.Regidx 11, regidx.Regidx 11, .ADDI)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

theorem decode28 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.compressed 0x60a2)).run m = .ok (.C_LDSP (1, regidx.Regidx 1)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

theorem decode29 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.compressed 0x0141)).run m = .ok (.C_ADDI (16, regidx.Regidx 2)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl


end Libp2p.PeerIdProto.RISCV64
