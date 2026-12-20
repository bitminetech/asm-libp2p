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
theorem decode5 (m : Machine)
    (_compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    (double : (currentlyEnabled .Ext_D).run m = .ok true m)
    (noIntFP : (currentlyEnabled .Ext_Zdinx).run m = .ok false m)
    (_multiplyEnabled : (currentlyEnabled .Ext_M).run m = .ok true m)
    {subset : Bool} (_multiplyOnly : (currentlyEnabled .Ext_Zmmul).run m = .ok subset m)
    {site : Site}
    (member : site ∈ ([⟨400, .base 0x12a57553, .F_BIN_RM_TYPE_D (fr 10,fr 10,.RM_DYN,fr 10,.FMUL_D), .F_BIN_RM_TYPE_D (fr 10,fr 10,.RM_DYN,fr 10,.FMUL_D)⟩,
     ⟨404, .base 0x078b3587, .LOAD_FP (120,r 22,fr 11,8), .LOAD_FP (120,r 22,fr 11,8)⟩,
     ⟨408, .base 0x12b578d3, .F_BIN_RM_TYPE_D (fr 11,fr 10,.RM_DYN,fr 17,.FMUL_D), .F_BIN_RM_TYPE_D (fr 11,fr 10,.RM_DYN,fr 17,.FMUL_D)⟩,
     ⟨412, .base 0x0310f0d3, .F_BIN_RM_TYPE_D (fr 17,fr 1,.RM_DYN,fr 1,.FADD_D), .F_BIN_RM_TYPE_D (fr 17,fr 1,.RM_DYN,fr 1,.FADD_D)⟩,
     ⟨416, .base 0x000b3587, .LOAD_FP (0,r 22,fr 11,8), .LOAD_FP (0,r 22,fr 11,8)⟩,
     ⟨420, .base 0x12b0f8d3, .F_BIN_RM_TYPE_D (fr 11,fr 1,.RM_DYN,fr 17,.FMUL_D), .F_BIN_RM_TYPE_D (fr 11,fr 1,.RM_DYN,fr 17,.FMUL_D)⟩,
     ⟨424, .base 0x03107053, .F_BIN_RM_TYPE_D (fr 17,fr 0,.RM_DYN,fr 0,.FADD_D), .F_BIN_RM_TYPE_D (fr 17,fr 0,.RM_DYN,fr 0,.FADD_D)⟩,
     ⟨428, .base 0x00198993, .ITYPE (1,r 19,r 19,.ADDI), .ITYPE (1,r 19,r 19,.ADDI)⟩,
     ⟨432, .base 0xed1ff06f, .JAL (2096848,r 0), .JAL (2096848,r 0)⟩,
     ⟨436, .base 0x410cb587, .LOAD_FP (1040,r 25,fr 11,8), .LOAD_FP (1040,r 25,fr 11,8)⟩,
     ⟨440, .base 0xf2000653, .F_UN_F_TYPE_D (r 0,fr 12,.FMV_D_X), .F_UN_F_TYPE_D (r 0,fr 12,.FMV_D_X)⟩,
     ⟨444, .base 0xa2b612d3, .F_BIN_X_TYPE_D (fr 11,fr 12,r 5,.FLT_D), .F_BIN_X_TYPE_D (fr 11,fr 12,r 5,.FLT_D)⟩,
     ⟨448, .base 0x02028263, .BTYPE (36,r 0,r 5,.BEQ), .BTYPE (36,r 0,r 5,.BEQ)⟩,
     ⟨452, .base 0xa2002f53, .F_BIN_X_TYPE_D (fr 0,fr 0,r 30,.FEQ_D), .F_BIN_X_TYPE_D (fr 0,fr 0,r 30,.FEQ_D)⟩,
     ⟨456, .base 0xa2b5afd3, .F_BIN_X_TYPE_D (fr 11,fr 11,r 31,.FEQ_D), .F_BIN_X_TYPE_D (fr 11,fr 11,r 31,.FEQ_D)⟩,
     ⟨460, .base 0x01ff7f33, .RTYPE (r 31,r 30,r 30,.AND), .RTYPE (r 31,r 30,r 30,.AND)⟩,
     ⟨464, .base 0x2ab00053, .F_BIN_F_TYPE_D (fr 11,fr 0,fr 0,.FMIN_D), .F_BIN_F_TYPE_D (fr 11,fr 0,fr 0,.FMIN_D)⟩,
     ⟨468, .base 0x000f1863, .BTYPE (16,r 0,r 30,.BNE), .BTYPE (16,r 0,r 30,.BNE)⟩,
     ⟨472, .base 0x00ffff37, .UTYPE (4095,r 30,.LUI), .UTYPE (4095,r 30,.LUI)⟩,
     ⟨476, .base 0x027f1f13, .SHIFTIOP (39,r 30,r 30,.SLLI), .SHIFTIOP (39,r 30,r 30,.SLLI)⟩] : List Site)) : site.encoding.decode.run m = .ok site.instr m := by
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
      _compressed, landingPads, _multiplyEnabled, _multiplyOnly, Bool.true_or, pause_enabled, double, noIntFP, dbl, validDoubleRegs,  ↓reduceIte]
    try rfl
  · simp only [Libp2p.YamuxHeader.RISCV64.Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true, maxSteps := 170000}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      _compressed, landingPads, _multiplyEnabled, _multiplyOnly, Bool.true_or, pause_enabled, double, noIntFP, dbl, validDoubleRegs,  ↓reduceIte]
    try rfl


end Libp2p.PeerScore.RISCV64
