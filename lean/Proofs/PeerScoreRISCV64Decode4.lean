import Models.PeerScoreRISCV64
import Proofs.RISCV64LinuxRAM

namespace Libp2p.PeerScore.RISCV64
private abbrev r : BitVec 5 → LeanRV64D.regidx := .Regidx
private abbrev fr : BitVec 5 → LeanRV64D.fregidx := .Fregidx
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Libp2p.YamuxHeader.RISCV64 (encodingAt decodeAt)

private theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : Machine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl

private theorem run_map {α β : Type} (f : α → β) (a : SailM α) (m : Machine) :
    ((f <$> a : SailM β).run m) = match a.run m with
    | .ok v m' => .ok (f v) m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Functor.map, EStateM.map]
  cases a m <;> rfl

private theorem run_pure {α : Type} (a : α) (m : Machine) :
    (pure a : SailM α).run m = .ok a m := rfl

private theorem run_decode_register (word : BitVec 5) (m : Machine) :
    (encdec_reg_backwards word).run m =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) m := rfl

private theorem pause_enabled (m : Machine) :
    (currentlyEnabled .Ext_Zihintpause).run m = .ok true m := by
  simp only [currentlyEnabled, hartSupports, run_pure]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
set_option linter.unusedSimpArgs false in
theorem decode4 (m : Machine)
    (_compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    (double : (currentlyEnabled .Ext_D).run m = .ok true m)
    (noIntFP : (currentlyEnabled .Ext_Zdinx).run m = .ok false m)
    (_multiplyEnabled : (currentlyEnabled .Ext_M).run m = .ok true m)
    {subset : Bool} (_multiplyOnly : (currentlyEnabled .Ext_Zmmul).run m = .ok subset m)
    {site : Site}
    (member : site ∈ ([⟨320, .base 0x058b3383, .LOAD (88,r 22,r 7,false,8), .LOAD (88,r 22,r 7,false,8)⟩,
     ⟨324, .base 0x0263f463, .BTYPE (40,r 6,r 7,.BGEU), .BTYPE (40,r 6,r 7,.BGEU)⟩,
     ⟨328, .base 0x020bb507, .LOAD_FP (32,r 23,fr 10,8), .LOAD_FP (32,r 23,fr 10,8)⟩,
     ⟨332, .base 0x048b3587, .LOAD_FP (72,r 22,fr 11,8), .LOAD_FP (72,r 22,fr 11,8)⟩,
     ⟨336, .base 0xa2b512d3, .F_BIN_X_TYPE_D (fr 11,fr 10,r 5,.FLT_D), .F_BIN_X_TYPE_D (fr 11,fr 10,r 5,.FLT_D)⟩,
     ⟨340, .base 0x00028c63, .BTYPE (24,r 0,r 5,.BEQ), .BTYPE (24,r 0,r 5,.BEQ)⟩,
     ⟨344, .base 0x0aa5f553, .F_BIN_RM_TYPE_D (fr 10,fr 11,.RM_DYN,fr 10,.FSUB_D), .F_BIN_RM_TYPE_D (fr 10,fr 11,.RM_DYN,fr 10,.FSUB_D)⟩,
     ⟨348, .base 0x12a57553, .F_BIN_RM_TYPE_D (fr 10,fr 10,.RM_DYN,fr 10,.FMUL_D), .F_BIN_RM_TYPE_D (fr 10,fr 10,.RM_DYN,fr 10,.FMUL_D)⟩,
     ⟨352, .base 0x038b3587, .LOAD_FP (56,r 22,fr 11,8), .LOAD_FP (56,r 22,fr 11,8)⟩,
     ⟨356, .base 0x12b578d3, .F_BIN_RM_TYPE_D (fr 11,fr 10,.RM_DYN,fr 17,.FMUL_D), .F_BIN_RM_TYPE_D (fr 11,fr 10,.RM_DYN,fr 17,.FMUL_D)⟩,
     ⟨360, .base 0x0310f0d3, .F_BIN_RM_TYPE_D (fr 17,fr 1,.RM_DYN,fr 1,.FADD_D), .F_BIN_RM_TYPE_D (fr 17,fr 1,.RM_DYN,fr 1,.FADD_D)⟩,
     ⟨364, .base 0x018bb507, .LOAD_FP (24,r 23,fr 10,8), .LOAD_FP (24,r 23,fr 10,8)⟩,
     ⟨368, .base 0x020b3587, .LOAD_FP (32,r 22,fr 11,8), .LOAD_FP (32,r 22,fr 11,8)⟩,
     ⟨372, .base 0x12b578d3, .F_BIN_RM_TYPE_D (fr 11,fr 10,.RM_DYN,fr 17,.FMUL_D), .F_BIN_RM_TYPE_D (fr 11,fr 10,.RM_DYN,fr 17,.FMUL_D)⟩,
     ⟨376, .base 0x0310f0d3, .F_BIN_RM_TYPE_D (fr 17,fr 1,.RM_DYN,fr 1,.FADD_D), .F_BIN_RM_TYPE_D (fr 17,fr 1,.RM_DYN,fr 1,.FADD_D)⟩,
     ⟨380, .base 0x028bb507, .LOAD_FP (40,r 23,fr 10,8), .LOAD_FP (40,r 23,fr 10,8)⟩,
     ⟨384, .base 0x068b3587, .LOAD_FP (104,r 22,fr 11,8), .LOAD_FP (104,r 22,fr 11,8)⟩,
     ⟨388, .base 0x12b578d3, .F_BIN_RM_TYPE_D (fr 11,fr 10,.RM_DYN,fr 17,.FMUL_D), .F_BIN_RM_TYPE_D (fr 11,fr 10,.RM_DYN,fr 17,.FMUL_D)⟩,
     ⟨392, .base 0x0310f0d3, .F_BIN_RM_TYPE_D (fr 17,fr 1,.RM_DYN,fr 1,.FADD_D), .F_BIN_RM_TYPE_D (fr 17,fr 1,.RM_DYN,fr 1,.FADD_D)⟩,
     ⟨396, .base 0x030bb507, .LOAD_FP (48,r 23,fr 10,8), .LOAD_FP (48,r 23,fr 10,8)⟩] : List Site)) : site.encoding.decode.run m = .ok site.instr m := by
  have dbl : (haveDoubleFPU ()).run m = .ok true m := by
    simp only [haveDoubleFPU, run_bind, double, noIntFP, run_pure, Bool.true_or]
  have wide (w : Nat) : (float_load_store_width_supported w).run m =
      if w = 8 then .ok true m else (float_load_store_width_supported w).run m := by
    split
    · subst w
      exact double
    · rfl
  have dyn (b : BitVec 3) : (encdec_rounding_mode_backwards b).run m =
      if b = 7 then .ok .RM_DYN m else (encdec_rounding_mode_backwards b).run m := by
    split
    · subst b
      rfl
    · rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [Libp2p.YamuxHeader.RISCV64.Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true, maxSteps := 170000}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      _compressed, landingPads, _multiplyEnabled, _multiplyOnly, Bool.true_or, pause_enabled, double, noIntFP, dbl, validDoubleRegs,  ↓reduceIte]
    try rfl
  · simp only [Libp2p.YamuxHeader.RISCV64.Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true, maxSteps := 170000}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      _compressed, landingPads, _multiplyEnabled, _multiplyOnly, Bool.true_or, pause_enabled, double, noIntFP, dbl, validDoubleRegs,  ↓reduceIte]
    try rfl
  · simp only [Libp2p.YamuxHeader.RISCV64.Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true, maxSteps := 170000}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      _compressed, landingPads, _multiplyEnabled, _multiplyOnly, Bool.true_or, pause_enabled, double, noIntFP, dbl, validDoubleRegs, ↓wide, ↓reduceIte]
    try rfl
  · simp only [Libp2p.YamuxHeader.RISCV64.Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true, maxSteps := 170000}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      _compressed, landingPads, _multiplyEnabled, _multiplyOnly, Bool.true_or, pause_enabled, double, noIntFP, dbl, validDoubleRegs, ↓wide, ↓reduceIte]
    try rfl
  · simp only [Libp2p.YamuxHeader.RISCV64.Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true, maxSteps := 170000}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      _compressed, landingPads, _multiplyEnabled, _multiplyOnly, Bool.true_or, pause_enabled, double, noIntFP, dbl, validDoubleRegs,  ↓reduceIte]
    try rfl
  · simp only [Libp2p.YamuxHeader.RISCV64.Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true, maxSteps := 170000}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      _compressed, landingPads, _multiplyEnabled, _multiplyOnly, Bool.true_or, pause_enabled, double, noIntFP, dbl, validDoubleRegs,  ↓reduceIte]
    try rfl
  · simp only [Libp2p.YamuxHeader.RISCV64.Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true, maxSteps := 170000}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      _compressed, landingPads, _multiplyEnabled, _multiplyOnly, Bool.true_or, pause_enabled, double, noIntFP, dbl, validDoubleRegs, ↓dyn, ↓reduceIte]
    try rfl
  · simp only [Libp2p.YamuxHeader.RISCV64.Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true, maxSteps := 170000}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      _compressed, landingPads, _multiplyEnabled, _multiplyOnly, Bool.true_or, pause_enabled, double, noIntFP, dbl, validDoubleRegs, ↓dyn, ↓reduceIte]
    try rfl
  · simp only [Libp2p.YamuxHeader.RISCV64.Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true, maxSteps := 170000}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      _compressed, landingPads, _multiplyEnabled, _multiplyOnly, Bool.true_or, pause_enabled, double, noIntFP, dbl, validDoubleRegs, ↓wide, ↓reduceIte]
    try rfl
  · simp only [Libp2p.YamuxHeader.RISCV64.Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true, maxSteps := 170000}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      _compressed, landingPads, _multiplyEnabled, _multiplyOnly, Bool.true_or, pause_enabled, double, noIntFP, dbl, validDoubleRegs, ↓dyn, ↓reduceIte]
    try rfl
  · simp only [Libp2p.YamuxHeader.RISCV64.Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true, maxSteps := 170000}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      _compressed, landingPads, _multiplyEnabled, _multiplyOnly, Bool.true_or, pause_enabled, double, noIntFP, dbl, validDoubleRegs, ↓dyn, ↓reduceIte]
    try rfl
  · simp only [Libp2p.YamuxHeader.RISCV64.Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true, maxSteps := 170000}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      _compressed, landingPads, _multiplyEnabled, _multiplyOnly, Bool.true_or, pause_enabled, double, noIntFP, dbl, validDoubleRegs, ↓wide, ↓reduceIte]
    try rfl
  · simp only [Libp2p.YamuxHeader.RISCV64.Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true, maxSteps := 170000}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      _compressed, landingPads, _multiplyEnabled, _multiplyOnly, Bool.true_or, pause_enabled, double, noIntFP, dbl, validDoubleRegs, ↓wide, ↓reduceIte]
    try rfl
  · simp only [Libp2p.YamuxHeader.RISCV64.Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true, maxSteps := 170000}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      _compressed, landingPads, _multiplyEnabled, _multiplyOnly, Bool.true_or, pause_enabled, double, noIntFP, dbl, validDoubleRegs, ↓dyn, ↓reduceIte]
    try rfl
  · simp only [Libp2p.YamuxHeader.RISCV64.Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true, maxSteps := 170000}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      _compressed, landingPads, _multiplyEnabled, _multiplyOnly, Bool.true_or, pause_enabled, double, noIntFP, dbl, validDoubleRegs, ↓dyn, ↓reduceIte]
    try rfl
  · simp only [Libp2p.YamuxHeader.RISCV64.Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true, maxSteps := 170000}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      _compressed, landingPads, _multiplyEnabled, _multiplyOnly, Bool.true_or, pause_enabled, double, noIntFP, dbl, validDoubleRegs, ↓wide, ↓reduceIte]
    try rfl
  · simp only [Libp2p.YamuxHeader.RISCV64.Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true, maxSteps := 170000}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      _compressed, landingPads, _multiplyEnabled, _multiplyOnly, Bool.true_or, pause_enabled, double, noIntFP, dbl, validDoubleRegs, ↓wide, ↓reduceIte]
    try rfl
  · simp only [Libp2p.YamuxHeader.RISCV64.Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true, maxSteps := 170000}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      _compressed, landingPads, _multiplyEnabled, _multiplyOnly, Bool.true_or, pause_enabled, double, noIntFP, dbl, validDoubleRegs, ↓dyn, ↓reduceIte]
    try rfl
  · simp only [Libp2p.YamuxHeader.RISCV64.Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true, maxSteps := 170000}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      _compressed, landingPads, _multiplyEnabled, _multiplyOnly, Bool.true_or, pause_enabled, double, noIntFP, dbl, validDoubleRegs, ↓dyn, ↓reduceIte]
    try rfl
  · simp only [Libp2p.YamuxHeader.RISCV64.Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true, maxSteps := 170000}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      _compressed, landingPads, _multiplyEnabled, _multiplyOnly, Bool.true_or, pause_enabled, double, noIntFP, dbl, validDoubleRegs, ↓wide, ↓reduceIte]
    try rfl


end Libp2p.PeerScore.RISCV64
