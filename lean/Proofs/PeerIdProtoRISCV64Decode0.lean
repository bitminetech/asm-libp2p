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

theorem decode0 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.compressed 0x1141)).run m = .ok (.C_ADDI (-16, regidx.Regidx 2)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

theorem decode1 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.compressed 0xe406)).run m = .ok (.C_SDSP (1, regidx.Regidx 1)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

theorem decode2 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.base 0x01053283)).run m = .ok (.LOAD (16, regidx.Regidx 10, regidx.Regidx 5, false, 8)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

theorem decode3 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.base 0x02a00313)).run m = .ok (.ITYPE (42, regidx.Regidx 0, regidx.Regidx 6, .ADDI)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

theorem decode4 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.base 0x04536263)).run m = .ok (.BTYPE (68, regidx.Regidx 5, regidx.Regidx 6, .BLTU)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

theorem decode5 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.base 0x03829293)).run m = .ok (.SHIFTIOP (56, regidx.Regidx 5, regidx.Regidx 5, .SLLI)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

theorem decode6 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.base 0x0055b023)).run m = .ok (.STORE (0, regidx.Regidx 5, regidx.Regidx 11, 8)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

theorem decode7 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.base 0x01853283)).run m = .ok (.LOAD (24, regidx.Regidx 10, regidx.Regidx 5, false, 8)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

theorem decode8 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.base 0x0055b423)).run m = .ok (.STORE (8, regidx.Regidx 5, regidx.Regidx 11, 8)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

theorem decode9 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.base 0x02053283)).run m = .ok (.LOAD (32, regidx.Regidx 10, regidx.Regidx 5, false, 8)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl


end Libp2p.PeerIdProto.RISCV64
