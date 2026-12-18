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

theorem decode10 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.base 0x0055b823)).run m = .ok (.STORE (16, regidx.Regidx 5, regidx.Regidx 11, 8)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

theorem decode11 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.base 0x02853283)).run m = .ok (.LOAD (40, regidx.Regidx 10, regidx.Regidx 5, false, 8)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

theorem decode12 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.base 0x0055bc23)).run m = .ok (.STORE (24, regidx.Regidx 5, regidx.Regidx 11, 8)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

theorem decode13 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.base 0x03053283)).run m = .ok (.LOAD (48, regidx.Regidx 10, regidx.Regidx 5, false, 8)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

theorem decode14 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.base 0x0255b023)).run m = .ok (.STORE (32, regidx.Regidx 5, regidx.Regidx 11, 8)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

theorem decode15 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.base 0x03853283)).run m = .ok (.LOAD (56, regidx.Regidx 10, regidx.Regidx 5, false, 8)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

theorem decode16 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.base 0x0255b423)).run m = .ok (.STORE (40, regidx.Regidx 5, regidx.Regidx 11, 8)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

theorem decode17 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.base 0x04053283)).run m = .ok (.LOAD (64, regidx.Regidx 10, regidx.Regidx 5, false, 8)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

theorem decode18 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.base 0x0255b823)).run m = .ok (.STORE (48, regidx.Regidx 5, regidx.Regidx 11, 8)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

theorem decode19 (m : Machine) (board : ScalarBoard m) :
    (Encoding.decode (.base 0x00000513)).run m = .ok (.ITYPE (0, regidx.Regidx 0, regidx.Regidx 10, .ADDI)) m := by
  have compressed := board.compressed
  have landingPads := run_currentlyEnabled_zicfilp m board.privilege board.security
  simp only [Encoding.decode]
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl


end Libp2p.PeerIdProto.RISCV64
