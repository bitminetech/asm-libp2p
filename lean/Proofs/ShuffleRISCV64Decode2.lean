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

theorem decode20 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.compressed 0x929e)).run m = .ok (.C_ADD (regidx.Regidx 5, regidx.Regidx 7)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

theorem decode21 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.base 0x00231e13)).run m = .ok (.SHIFTIOP (2, regidx.Regidx 6, regidx.Regidx 28, .SLLI)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

theorem decode22 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.compressed 0x9e1e)).run m = .ok (.C_ADD (regidx.Regidx 28, regidx.Regidx 7)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

theorem decode23 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.base 0x0002ae83)).run m = .ok (.LOAD (0, regidx.Regidx 5, regidx.Regidx 29, false, 4)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

theorem decode24 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.base 0x000e2f03)).run m = .ok (.LOAD (0, regidx.Regidx 28, regidx.Regidx 30, false, 4)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

theorem decode25 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.base 0x01e2a023)).run m = .ok (.STORE (0, regidx.Regidx 30, regidx.Regidx 5, 4)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

theorem decode26 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.base 0x01de2023)).run m = .ok (.STORE (0, regidx.Regidx 29, regidx.Regidx 28, 4)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

theorem decode27 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.compressed 0xb7f1)).run m = .ok (.C_J (-26)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

theorem decode28 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.compressed 0x4501)).run m = .ok (.C_LI (0, regidx.Regidx 10)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

theorem decode29 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.compressed 0x70a2)).run m = .ok (.C_LDSP (5, regidx.Regidx 1)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl


end Libp2p.Shuffle.RISCV64
