import Proofs.ShuffleRISCV64Branch

noncomputable section
namespace Libp2p.Shuffle.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open LeanRV64D LeanRV64D.Functions
open VarintLength.RISCV64 (Encoding Site)
open MplexHeader.RISCV64 (jumpOffset jumpWord)
set_option maxRecDepth 50000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem decode0 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.compressed 0x7179)).run m = .ok (.C_ADDI16SP (-3)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

theorem decode1 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.compressed 0xf406)).run m = .ok (.C_SDSP (5, regidx.Regidx 1)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

theorem decode2 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.base 0x0005b283)).run m = .ok (.LOAD (0, regidx.Regidx 11, regidx.Regidx 5, false, 8)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

theorem decode3 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.base 0x0085b303)).run m = .ok (.LOAD (8, regidx.Regidx 11, regidx.Regidx 6, false, 8)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

theorem decode4 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.compressed 0x028a)).run m = .ok (.C_SLLI (2, regidx.Regidx 5)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

theorem decode5 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.compressed 0x92aa)).run m = .ok (.C_ADD (regidx.Regidx 5, regidx.Regidx 10)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

theorem decode6 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.compressed 0xe432)).run m = .ok (.C_SDSP (1, regidx.Regidx 12)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

theorem decode7 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.compressed 0xe816)).run m = .ok (.C_SDSP (2, regidx.Regidx 5)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

theorem decode8 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.compressed 0x4385)).run m = .ok (.C_LI (1, regidx.Regidx 7)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

theorem decode9 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.base 0x0263fa63)).run m = .ok (.BTYPE (52, regidx.Regidx 6, regidx.Regidx 7, .BGEU)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl


end Libp2p.Shuffle.RISCV64
