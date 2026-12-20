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
theorem decode7 (m : Machine)
    (_compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    (double : (currentlyEnabled .Ext_D).run m = .ok true m)
    (noIntFP : (currentlyEnabled .Ext_Zdinx).run m = .ok false m)
    (_multiplyEnabled : (currentlyEnabled .Ext_M).run m = .ok true m)
    {subset : Bool} (_multiplyOnly : (currentlyEnabled .Ext_Zmmul).run m = .ok subset m)
    {site : Site}
    (member : site ∈ ([⟨560, .base 0x0804b507, .LOAD_FP (128,r 9,fr 10,8), .LOAD_FP (128,r 9,fr 10,8)⟩,
     ⟨564, .base 0x400cb587, .LOAD_FP (1024,r 25,fr 11,8), .LOAD_FP (1024,r 25,fr 11,8)⟩,
     ⟨568, .base 0xa2a592d3, .F_BIN_X_TYPE_D (fr 10,fr 11,r 5,.FLT_D), .F_BIN_X_TYPE_D (fr 10,fr 11,r 5,.FLT_D)⟩,
     ⟨572, .base 0x00028c63, .BTYPE (24,r 0,r 5,.BEQ), .BTYPE (24,r 0,r 5,.BEQ)⟩,
     ⟨576, .base 0x0ab57553, .F_BIN_RM_TYPE_D (fr 11,fr 10,.RM_DYN,fr 10,.FSUB_D), .F_BIN_RM_TYPE_D (fr 11,fr 10,.RM_DYN,fr 10,.FSUB_D)⟩,
     ⟨580, .base 0x12a57553, .F_BIN_RM_TYPE_D (fr 10,fr 10,.RM_DYN,fr 10,.FMUL_D), .F_BIN_RM_TYPE_D (fr 10,fr 10,.RM_DYN,fr 10,.FMUL_D)⟩,
     ⟨584, .base 0x3f8cb587, .LOAD_FP (1016,r 25,fr 11,8), .LOAD_FP (1016,r 25,fr 11,8)⟩,
     ⟨588, .base 0x12b578d3, .F_BIN_RM_TYPE_D (fr 11,fr 10,.RM_DYN,fr 17,.FMUL_D), .F_BIN_RM_TYPE_D (fr 11,fr 10,.RM_DYN,fr 17,.FMUL_D)⟩,
     ⟨592, .base 0x03107053, .F_BIN_RM_TYPE_D (fr 17,fr 0,.RM_DYN,fr 0,.FADD_D), .F_BIN_RM_TYPE_D (fr 17,fr 0,.RM_DYN,fr 0,.FADD_D)⟩,
     ⟨596, .base 0x000c3027, .STORE_FP (0,fr 0,r 24,8), .STORE_FP (0,fr 0,r 24,8)⟩,
     ⟨600, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
     ⟨604, .base 0x00013083, .LOAD (0,r 2,r 1,false,8), .LOAD (0,r 2,r 1,false,8)⟩,
     ⟨608, .base 0x00813403, .LOAD (8,r 2,r 8,false,8), .LOAD (8,r 2,r 8,false,8)⟩,
     ⟨612, .base 0x01013483, .LOAD (16,r 2,r 9,false,8), .LOAD (16,r 2,r 9,false,8)⟩,
     ⟨616, .base 0x01813903, .LOAD (24,r 2,r 18,false,8), .LOAD (24,r 2,r 18,false,8)⟩,
     ⟨620, .base 0x02013983, .LOAD (32,r 2,r 19,false,8), .LOAD (32,r 2,r 19,false,8)⟩,
     ⟨624, .base 0x02813a03, .LOAD (40,r 2,r 20,false,8), .LOAD (40,r 2,r 20,false,8)⟩,
     ⟨628, .base 0x03013a83, .LOAD (48,r 2,r 21,false,8), .LOAD (48,r 2,r 21,false,8)⟩,
     ⟨632, .base 0x03813b03, .LOAD (56,r 2,r 22,false,8), .LOAD (56,r 2,r 22,false,8)⟩,
     ⟨636, .base 0x04013b83, .LOAD (64,r 2,r 23,false,8), .LOAD (64,r 2,r 23,false,8)⟩] : List Site)) : site.encoding.decode.run m = .ok site.instr m := by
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
