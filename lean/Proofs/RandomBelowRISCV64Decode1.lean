import Proofs.RandomBelowRISCV64Branch

noncomputable section
namespace Libp2p.RandomBelow.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open LeanRV64D LeanRV64D.Functions
open VarintLength.RISCV64 (Encoding Site)
open MplexHeader.RISCV64 (jumpOffset jumpWord)
set_option maxRecDepth 50000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem decode10 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.base 0x03f2de93)).run m = .ok (.SHIFTIOP (63, regidx.Regidx 5, regidx.Regidx 29, .SRLI)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

theorem decode11 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.compressed 0x9296)).run m = .ok (.C_ADD (regidx.Regidx 5, regidx.Regidx 5)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

theorem decode12 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.compressed 0x939e)).run m = .ok (.C_ADD (regidx.Regidx 7, regidx.Regidx 7)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

theorem decode13 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.compressed 0x93f6)).run m = .ok (.C_ADD (regidx.Regidx 7, regidx.Regidx 29)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

theorem decode14 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.base 0x0063beb3)).run m = .ok (.RTYPE (regidx.Regidx 6, regidx.Regidx 7, regidx.Regidx 29, .SLTU)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

theorem decode15 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.compressed 0x1efd)).run m = .ok (.C_ADDI (-1, regidx.Regidx 29)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

theorem decode16 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.base 0x006efeb3)).run m = .ok (.RTYPE (regidx.Regidx 6, regidx.Regidx 29, regidx.Regidx 29, .AND)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

theorem decode17 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.base 0x41d383b3)).run m = .ok (.RTYPE (regidx.Regidx 29, regidx.Regidx 7, regidx.Regidx 7, .SUB)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

theorem decode18 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.compressed 0x1e7d)).run m = .ok (.C_ADDI (-1, regidx.Regidx 28)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

theorem decode19 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.base 0xfe0e13e3)).run m = .ok (.BTYPE (-26, regidx.Regidx 0, regidx.Regidx 28, .BNE)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl


end Libp2p.RandomBelow.RISCV64
