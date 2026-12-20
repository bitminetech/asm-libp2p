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
theorem decode3 (m : Machine)
    (_compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    (double : (currentlyEnabled .Ext_D).run m = .ok true m)
    (noIntFP : (currentlyEnabled .Ext_Zdinx).run m = .ok false m)
    (_multiplyEnabled : (currentlyEnabled .Ext_M).run m = .ok true m)
    {subset : Bool} (_multiplyOnly : (currentlyEnabled .Ext_Zmmul).run m = .ok subset m)
    {site : Site}
    (member : site ∈ ([⟨240, .base 0x06028e63, .BTYPE (124,r 0,r 5,.BEQ), .BTYPE (124,r 0,r 5,.BEQ)⟩,
     ⟨244, .base 0x008bb303, .LOAD (8,r 23,r 6,false,8), .LOAD (8,r 23,r 6,false,8)⟩,
     ⟨248, .base 0x406a8333, .RTYPE (r 6,r 21,r 6,.SUB), .RTYPE (r 6,r 21,r 6,.SUB)⟩,
     ⟨252, .base 0x010b3383, .LOAD (16,r 22,r 7,false,8), .LOAD (16,r 22,r 7,false,8)⟩,
     ⟨256, .base 0x00039463, .BTYPE (8,r 0,r 7,.BNE), .BTYPE (8,r 0,r 7,.BNE)⟩,
     ⟨260, .base 0x00100393, .ITYPE (1,r 0,r 7,.ADDI), .ITYPE (1,r 0,r 7,.ADDI)⟩,
     ⟨264, .base 0x02735e33, .DIV (r 7,r 6,r 28,true), .DIV (r 7,r 6,r 28,true)⟩,
     ⟨268, .base 0xd23e7553, .F_UN_RM_XF_TYPE_D (r 28,.RM_DYN,fr 10,.FCVT_D_LU), .F_UN_RM_XF_TYPE_D (r 28,.RM_DYN,fr 10,.FCVT_D_LU)⟩,
     ⟨272, .base 0x018b3587, .LOAD_FP (24,r 22,fr 11,8), .LOAD_FP (24,r 22,fr 11,8)⟩,
     ⟨276, .base 0xa2a52f53, .F_BIN_X_TYPE_D (fr 10,fr 10,r 30,.FEQ_D), .F_BIN_X_TYPE_D (fr 10,fr 10,r 30,.FEQ_D)⟩,
     ⟨280, .base 0xa2b5afd3, .F_BIN_X_TYPE_D (fr 11,fr 11,r 31,.FEQ_D), .F_BIN_X_TYPE_D (fr 11,fr 11,r 31,.FEQ_D)⟩,
     ⟨284, .base 0x01ff7f33, .RTYPE (r 31,r 30,r 30,.AND), .RTYPE (r 31,r 30,r 30,.AND)⟩,
     ⟨288, .base 0x2ab50553, .F_BIN_F_TYPE_D (fr 11,fr 10,fr 10,.FMIN_D), .F_BIN_F_TYPE_D (fr 11,fr 10,fr 10,.FMIN_D)⟩,
     ⟨292, .base 0x000f1863, .BTYPE (16,r 0,r 30,.BNE), .BTYPE (16,r 0,r 30,.BNE)⟩,
     ⟨296, .base 0x00ffff37, .UTYPE (4095,r 30,.LUI), .UTYPE (4095,r 30,.LUI)⟩,
     ⟨300, .base 0x027f1f13, .SHIFTIOP (39,r 30,r 30,.SLLI), .SHIFTIOP (39,r 30,r 30,.SLLI)⟩,
     ⟨304, .base 0xf20f0553, .F_UN_F_TYPE_D (r 30,fr 10,.FMV_D_X), .F_UN_F_TYPE_D (r 30,fr 10,.FMV_D_X)⟩,
     ⟨308, .base 0x008b3587, .LOAD_FP (8,r 22,fr 11,8), .LOAD_FP (8,r 22,fr 11,8)⟩,
     ⟨312, .base 0x12b578d3, .F_BIN_RM_TYPE_D (fr 11,fr 10,.RM_DYN,fr 17,.FMUL_D), .F_BIN_RM_TYPE_D (fr 11,fr 10,.RM_DYN,fr 17,.FMUL_D)⟩,
     ⟨316, .base 0x0310f0d3, .F_BIN_RM_TYPE_D (fr 17,fr 1,.RM_DYN,fr 1,.FADD_D), .F_BIN_RM_TYPE_D (fr 17,fr 1,.RM_DYN,fr 1,.FADD_D)⟩] : List Site)) : site.encoding.decode.run m = .ok site.instr m := by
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


end Libp2p.PeerScore.RISCV64
