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
theorem decode6 (m : Machine)
    (_compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    (double : (currentlyEnabled .Ext_D).run m = .ok true m)
    (noIntFP : (currentlyEnabled .Ext_Zdinx).run m = .ok false m)
    (_multiplyEnabled : (currentlyEnabled .Ext_M).run m = .ok true m)
    {subset : Bool} (_multiplyOnly : (currentlyEnabled .Ext_Zmmul).run m = .ok subset m)
    {site : Site}
    (member : site ∈ ([⟨480, .base 0xf20f0053, .F_UN_F_TYPE_D (r 30,fr 0,.FMV_D_X), .F_UN_F_TYPE_D (r 30,fr 0,.FMV_D_X)⟩,
     ⟨484, .base 0x0784b507, .LOAD_FP (120,r 9,fr 10,8), .LOAD_FP (120,r 9,fr 10,8)⟩,
     ⟨488, .base 0x3e0cb587, .LOAD_FP (992,r 25,fr 11,8), .LOAD_FP (992,r 25,fr 11,8)⟩,
     ⟨492, .base 0x12b578d3, .F_BIN_RM_TYPE_D (fr 11,fr 10,.RM_DYN,fr 17,.FMUL_D), .F_BIN_RM_TYPE_D (fr 11,fr 10,.RM_DYN,fr 17,.FMUL_D)⟩,
     ⟨496, .base 0x03107053, .F_BIN_RM_TYPE_D (fr 17,fr 0,.RM_DYN,fr 0,.FADD_D), .F_BIN_RM_TYPE_D (fr 17,fr 0,.RM_DYN,fr 0,.FADD_D)⟩,
     ⟨500, .base 0x06013827, .STORE_FP (112,fr 0,r 2,8), .STORE_FP (112,fr 0,r 2,8)⟩,
     ⟨504, .base 0x000c8513, .ITYPE (0,r 25,r 10,.ADDI), .ITYPE (0,r 25,r 10,.ADDI)⟩,
     ⟨508, .base 0x06048593, .ITYPE (96,r 9,r 11,.ADDI), .ITYPE (96,r 9,r 11,.ADDI)⟩,
     ⟨512, .base 0x07810613, .ITYPE (120,r 2,r 12,.ADDI), .ITYPE (120,r 2,r 12,.ADDI)⟩,
     ⟨516, .base 0x09c000ef, .JAL (156,r 1), .JAL (156,r 1)⟩,
     ⟨520, .base 0x07813503, .LOAD (120,r 2,r 10,false,8), .LOAD (120,r 2,r 10,false,8)⟩,
     ⟨524, .base 0x07013007, .LOAD_FP (112,r 2,fr 0,8), .LOAD_FP (112,r 2,fr 0,8)⟩,
     ⟨528, .base 0x3f0cb283, .LOAD (1008,r 25,r 5,false,8), .LOAD (1008,r 25,r 5,false,8)⟩,
     ⟨532, .base 0x00a2fe63, .BTYPE (28,r 10,r 5,.BGEU), .BTYPE (28,r 10,r 5,.BGEU)⟩,
     ⟨536, .base 0x40550533, .RTYPE (r 5,r 10,r 10,.SUB), .RTYPE (r 5,r 10,r 10,.SUB)⟩,
     ⟨540, .base 0xd2357553, .F_UN_RM_XF_TYPE_D (r 10,.RM_DYN,fr 10,.FCVT_D_LU), .F_UN_RM_XF_TYPE_D (r 10,.RM_DYN,fr 10,.FCVT_D_LU)⟩,
     ⟨544, .base 0x12a57553, .F_BIN_RM_TYPE_D (fr 10,fr 10,.RM_DYN,fr 10,.FMUL_D), .F_BIN_RM_TYPE_D (fr 10,fr 10,.RM_DYN,fr 10,.FMUL_D)⟩,
     ⟨548, .base 0x3e8cb587, .LOAD_FP (1000,r 25,fr 11,8), .LOAD_FP (1000,r 25,fr 11,8)⟩,
     ⟨552, .base 0x12b578d3, .F_BIN_RM_TYPE_D (fr 11,fr 10,.RM_DYN,fr 17,.FMUL_D), .F_BIN_RM_TYPE_D (fr 11,fr 10,.RM_DYN,fr 17,.FMUL_D)⟩,
     ⟨556, .base 0x03107053, .F_BIN_RM_TYPE_D (fr 17,fr 0,.RM_DYN,fr 0,.FADD_D), .F_BIN_RM_TYPE_D (fr 17,fr 0,.RM_DYN,fr 0,.FADD_D)⟩] : List Site)) : site.encoding.decode.run m = .ok site.instr m := by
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


end Libp2p.PeerScore.RISCV64
