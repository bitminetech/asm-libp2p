import Models.VarintPutRISCV64

noncomputable section

namespace Libp2p.Observed.RISCV64

open LeanRV64D LeanRV64D.Functions
open Libp2p.VarintPut.RISCV64 (Encoding Machine)

/-- Exact bytes of the resolved Linux runner symbol through its return. -/
def image : List UInt8 :=
  [0x83, 0xb8, 0x05, 0x00, 0xaa, 0x85, 0x32, 0x85, 0x23, 0x34, 0x05, 0x00, 0x23, 0x38,
   0x05, 0x00, 0x23, 0x3c, 0x05, 0x00, 0x13, 0x06, 0x85, 0x00, 0x94, 0x61, 0x11, 0x47,
   0x91, 0x47, 0x19, 0x48, 0x63, 0x95, 0x06, 0x01, 0x13, 0x07, 0x90, 0x02, 0xc1, 0x47,
   0x23, 0x00, 0xe6, 0x00, 0x05, 0x06, 0x93, 0x86, 0x05, 0x01, 0x03, 0xc7, 0x06, 0x00,
   0x23, 0x00, 0xe6, 0x00, 0x85, 0x06, 0x05, 0x06, 0xfd, 0x17, 0xed, 0xfb, 0x63, 0x97,
   0x08, 0x00, 0x19, 0x47, 0x23, 0x00, 0xe6, 0x00, 0x05, 0x06, 0x09, 0xa8, 0x13, 0x07,
   0x10, 0x09, 0x23, 0x00, 0xe6, 0x00, 0x09, 0x47, 0xa3, 0x00, 0xe6, 0x00, 0x09, 0x06,
   0x98, 0x65, 0x93, 0x57, 0x87, 0x00, 0x23, 0x00, 0xf6, 0x00, 0xa3, 0x00, 0xe6, 0x00,
   0x09, 0x06, 0x63, 0x8a, 0x08, 0x00, 0x13, 0x07, 0xd0, 0x0c, 0x23, 0x00, 0xe6, 0x00,
   0x0d, 0x47, 0xa3, 0x00, 0xe6, 0x00, 0x09, 0x06, 0x09, 0x8e, 0x61, 0x16, 0x10, 0xe1,
   0x01, 0x45, 0x82, 0x80]

def encodings : List Encoding :=
  [.base 0x0005b883, .compressed 0x85aa, .compressed 0x8532, .base 0x00053423,
   .base 0x00053823, .base 0x00053c23, .base 0x00850613, .compressed 0x6194,
   .compressed 0x4711, .compressed 0x4791, .compressed 0x4819, .base 0x01069563,
   .base 0x02900713, .compressed 0x47c1, .base 0x00e60023, .compressed 0x0605,
   .base 0x01058693, .base 0x0006c703, .base 0x00e60023, .compressed 0x0685,
   .compressed 0x0605, .compressed 0x17fd, .compressed 0xfbed, .base 0x00089763,
   .compressed 0x4719, .base 0x00e60023, .compressed 0x0605, .compressed 0xa809,
   .base 0x09100713, .base 0x00e60023, .compressed 0x4709, .base 0x00e600a3,
   .compressed 0x0609, .compressed 0x6598, .base 0x00875793, .base 0x00f60023,
   .base 0x00e600a3, .compressed 0x0609, .base 0x00088a63, .base 0x0cd00713,
   .base 0x00e60023, .compressed 0x470d, .base 0x00e600a3, .compressed 0x0609,
   .compressed 0x8e09, .compressed 0x1661, .compressed 0xe110, .compressed 0x4501,
   .compressed 0x8082]

theorem image_is_encodings : image = encodings.flatMap Encoding.bytes := by
  decide +kernel

private theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : Machine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl

private theorem run_pure {α : Type} (a : α) (m : Machine) :
    (pure a : SailM α).run m = .ok a m := rfl

private theorem decode_register (word : BitVec 5) (m : Machine) :
    (encdec_reg_backwards word).run m = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) m := rfl

private theorem pause_enabled (m : Machine) : (currentlyEnabled .Ext_Zihintpause).run m = .ok true m := by
  simp only [currentlyEnabled, hartSupports, run_pure]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem decode_0005b883 (m : Machine)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x0005b883).run m =
      .ok (.LOAD (0, .Regidx 11, .Regidx 17, false, 8)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, pause_enabled, landingPads, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem decode_85aa (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x85aa).run m =
      .ok (.C_MV (.Regidx 11, .Regidx 10)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, compressed, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem decode_8532 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x8532).run m =
      .ok (.C_MV (.Regidx 10, .Regidx 12)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, compressed, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem decode_00053423 (m : Machine)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x00053423).run m =
      .ok (.STORE (8, .Regidx 0, .Regidx 10, 8)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, pause_enabled, landingPads, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem decode_00053823 (m : Machine)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x00053823).run m =
      .ok (.STORE (16, .Regidx 0, .Regidx 10, 8)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, pause_enabled, landingPads, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem decode_00053c23 (m : Machine)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x00053c23).run m =
      .ok (.STORE (24, .Regidx 0, .Regidx 10, 8)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, pause_enabled, landingPads, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem decode_00850613 (m : Machine)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x00850613).run m =
      .ok (.ITYPE (8, .Regidx 10, .Regidx 12, .ADDI)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, pause_enabled, landingPads, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem decode_6194 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x6194).run m =
      .ok (.C_LD (0, .Cregidx 3, .Cregidx 5)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, compressed, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem decode_4711 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x4711).run m =
      .ok (.C_LI (4, .Regidx 14)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, compressed, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem decode_4791 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x4791).run m =
      .ok (.C_LI (4, .Regidx 15)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, compressed, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem decode_4819 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x4819).run m =
      .ok (.C_LI (6, .Regidx 16)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, compressed, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem decode_01069563 (m : Machine)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x01069563).run m =
      .ok (.BTYPE (10, .Regidx 16, .Regidx 13, .BNE)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, encdec_bop_backwards, pause_enabled, landingPads, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem decode_02900713 (m : Machine)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x02900713).run m =
      .ok (.ITYPE (41, .Regidx 0, .Regidx 14, .ADDI)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, pause_enabled, landingPads, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem decode_47c1 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x47c1).run m =
      .ok (.C_LI (16, .Regidx 15)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, compressed, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem decode_00e60023 (m : Machine)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x00e60023).run m =
      .ok (.STORE (0, .Regidx 14, .Regidx 12, 1)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, pause_enabled, landingPads, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem decode_0605 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x0605).run m =
      .ok (.C_ADDI (1, .Regidx 12)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, compressed, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem decode_01058693 (m : Machine)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x01058693).run m =
      .ok (.ITYPE (16, .Regidx 11, .Regidx 13, .ADDI)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, pause_enabled, landingPads, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem decode_0006c703 (m : Machine)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x0006c703).run m =
      .ok (.LOAD (0, .Regidx 13, .Regidx 14, true, 1)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, pause_enabled, landingPads, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem decode_0685 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x0685).run m =
      .ok (.C_ADDI (1, .Regidx 13)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, compressed, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem decode_17fd (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x17fd).run m =
      .ok (.C_ADDI ((-1), .Regidx 15)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, compressed, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem decode_fbed (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0xfbed).run m =
      .ok (.C_BNEZ (-7, .Cregidx 7)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, compressed, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem decode_00089763 (m : Machine)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x00089763).run m =
      .ok (.BTYPE (14, .Regidx 0, .Regidx 17, .BNE)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, encdec_bop_backwards, pause_enabled, landingPads, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem decode_4719 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x4719).run m =
      .ok (.C_LI (6, .Regidx 14)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, compressed, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem decode_a809 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0xa809).run m =
      .ok (.C_J (9)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, compressed, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem decode_09100713 (m : Machine)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x09100713).run m =
      .ok (.ITYPE (145, .Regidx 0, .Regidx 14, .ADDI)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, pause_enabled, landingPads, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem decode_4709 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x4709).run m =
      .ok (.C_LI (2, .Regidx 14)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, compressed, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem decode_00e600a3 (m : Machine)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x00e600a3).run m =
      .ok (.STORE (1, .Regidx 14, .Regidx 12, 1)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, pause_enabled, landingPads, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem decode_0609 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x0609).run m =
      .ok (.C_ADDI (2, .Regidx 12)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, compressed, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem decode_6598 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x6598).run m =
      .ok (.C_LD (1, .Cregidx 3, .Cregidx 6)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, compressed, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem decode_00875793 (m : Machine)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x00875793).run m =
      .ok (.SHIFTIOP (8, .Regidx 14, .Regidx 15, .SRLI)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, pause_enabled, landingPads, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem decode_00f60023 (m : Machine)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x00f60023).run m =
      .ok (.STORE (0, .Regidx 15, .Regidx 12, 1)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, pause_enabled, landingPads, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem decode_00088a63 (m : Machine)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x00088a63).run m =
      .ok (.BTYPE (20, .Regidx 0, .Regidx 17, .BEQ)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, encdec_bop_backwards, pause_enabled, landingPads, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem decode_0cd00713 (m : Machine)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x0cd00713).run m =
      .ok (.ITYPE (205, .Regidx 0, .Regidx 14, .ADDI)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, pause_enabled, landingPads, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem decode_470d (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x470d).run m =
      .ok (.C_LI (3, .Regidx 14)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, compressed, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem decode_8e09 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x8e09).run m =
      .ok (.C_SUB (.Cregidx 4, .Cregidx 2)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, compressed, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem decode_1661 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x1661).run m =
      .ok (.C_ADDI ((-8), .Regidx 12)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, compressed, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem decode_e110 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0xe110).run m =
      .ok (.C_SD (0, .Cregidx 2, .Cregidx 4)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, compressed, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem decode_4501 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x4501).run m =
      .ok (.C_LI (0, .Regidx 10)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, compressed, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem decode_8082 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x8082).run m =
      .ok (.C_JR (.Regidx 1)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, compressed, ↓reduceIte]
  rfl
structure Site where
  offset : Nat
  encoding : Encoding
  instr : instruction

def sites : List Site :=
  [⟨0, .base 0x0005b883, .LOAD (0, .Regidx 11, .Regidx 17, false, 8)⟩,
   ⟨4, .compressed 0x85aa, .C_MV (.Regidx 11, .Regidx 10)⟩,
   ⟨6, .compressed 0x8532, .C_MV (.Regidx 10, .Regidx 12)⟩,
   ⟨8, .base 0x00053423, .STORE (8, .Regidx 0, .Regidx 10, 8)⟩,
   ⟨12, .base 0x00053823, .STORE (16, .Regidx 0, .Regidx 10, 8)⟩,
   ⟨16, .base 0x00053c23, .STORE (24, .Regidx 0, .Regidx 10, 8)⟩,
   ⟨20, .base 0x00850613, .ITYPE (8, .Regidx 10, .Regidx 12, .ADDI)⟩,
   ⟨24, .compressed 0x6194, .C_LD (0, .Cregidx 3, .Cregidx 5)⟩,
   ⟨26, .compressed 0x4711, .C_LI (4, .Regidx 14)⟩,
   ⟨28, .compressed 0x4791, .C_LI (4, .Regidx 15)⟩,
   ⟨30, .compressed 0x4819, .C_LI (6, .Regidx 16)⟩,
   ⟨32, .base 0x01069563, .BTYPE (10, .Regidx 16, .Regidx 13, .BNE)⟩,
   ⟨36, .base 0x02900713, .ITYPE (41, .Regidx 0, .Regidx 14, .ADDI)⟩,
   ⟨40, .compressed 0x47c1, .C_LI (16, .Regidx 15)⟩,
   ⟨42, .base 0x00e60023, .STORE (0, .Regidx 14, .Regidx 12, 1)⟩,
   ⟨46, .compressed 0x0605, .C_ADDI (1, .Regidx 12)⟩,
   ⟨48, .base 0x01058693, .ITYPE (16, .Regidx 11, .Regidx 13, .ADDI)⟩,
   ⟨52, .base 0x0006c703, .LOAD (0, .Regidx 13, .Regidx 14, true, 1)⟩,
   ⟨56, .base 0x00e60023, .STORE (0, .Regidx 14, .Regidx 12, 1)⟩,
   ⟨60, .compressed 0x0685, .C_ADDI (1, .Regidx 13)⟩,
   ⟨62, .compressed 0x0605, .C_ADDI (1, .Regidx 12)⟩,
   ⟨64, .compressed 0x17fd, .C_ADDI ((-1), .Regidx 15)⟩,
   ⟨66, .compressed 0xfbed, .C_BNEZ (-7, .Cregidx 7)⟩,
   ⟨68, .base 0x00089763, .BTYPE (14, .Regidx 0, .Regidx 17, .BNE)⟩,
   ⟨72, .compressed 0x4719, .C_LI (6, .Regidx 14)⟩,
   ⟨74, .base 0x00e60023, .STORE (0, .Regidx 14, .Regidx 12, 1)⟩,
   ⟨78, .compressed 0x0605, .C_ADDI (1, .Regidx 12)⟩,
   ⟨80, .compressed 0xa809, .C_J (9)⟩,
   ⟨82, .base 0x09100713, .ITYPE (145, .Regidx 0, .Regidx 14, .ADDI)⟩,
   ⟨86, .base 0x00e60023, .STORE (0, .Regidx 14, .Regidx 12, 1)⟩,
   ⟨90, .compressed 0x4709, .C_LI (2, .Regidx 14)⟩,
   ⟨92, .base 0x00e600a3, .STORE (1, .Regidx 14, .Regidx 12, 1)⟩,
   ⟨96, .compressed 0x0609, .C_ADDI (2, .Regidx 12)⟩,
   ⟨98, .compressed 0x6598, .C_LD (1, .Cregidx 3, .Cregidx 6)⟩,
   ⟨100, .base 0x00875793, .SHIFTIOP (8, .Regidx 14, .Regidx 15, .SRLI)⟩,
   ⟨104, .base 0x00f60023, .STORE (0, .Regidx 15, .Regidx 12, 1)⟩,
   ⟨108, .base 0x00e600a3, .STORE (1, .Regidx 14, .Regidx 12, 1)⟩,
   ⟨112, .compressed 0x0609, .C_ADDI (2, .Regidx 12)⟩,
   ⟨114, .base 0x00088a63, .BTYPE (20, .Regidx 0, .Regidx 17, .BEQ)⟩,
   ⟨118, .base 0x0cd00713, .ITYPE (205, .Regidx 0, .Regidx 14, .ADDI)⟩,
   ⟨122, .base 0x00e60023, .STORE (0, .Regidx 14, .Regidx 12, 1)⟩,
   ⟨126, .compressed 0x470d, .C_LI (3, .Regidx 14)⟩,
   ⟨128, .base 0x00e600a3, .STORE (1, .Regidx 14, .Regidx 12, 1)⟩,
   ⟨132, .compressed 0x0609, .C_ADDI (2, .Regidx 12)⟩,
   ⟨134, .compressed 0x8e09, .C_SUB (.Cregidx 4, .Cregidx 2)⟩,
   ⟨136, .compressed 0x1661, .C_ADDI ((-8), .Regidx 12)⟩,
   ⟨138, .compressed 0xe110, .C_SD (0, .Cregidx 2, .Cregidx 4)⟩,
   ⟨140, .compressed 0x4501, .C_LI (0, .Regidx 10)⟩,
   ⟨142, .compressed 0x8082, .C_JR (.Regidx 1)⟩]

theorem sites_encodings : sites.map Site.encoding = encodings := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem encoding_at {site : Site} (member : site ∈ sites) :
    Libp2p.VarintPut.RISCV64.encodingAt (image.map UInt8.toBitVec) site.offset = some site.encoding := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem decoded_site (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    {site : Site} (member : site ∈ sites) :
    site.encoding.decode.run m = .ok site.instr m := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact decode_0005b883 m landingPads
  · exact decode_85aa m compressed
  · exact decode_8532 m compressed
  · exact decode_00053423 m landingPads
  · exact decode_00053823 m landingPads
  · exact decode_00053c23 m landingPads
  · exact decode_00850613 m landingPads
  · exact decode_6194 m compressed
  · exact decode_4711 m compressed
  · exact decode_4791 m compressed
  · exact decode_4819 m compressed
  · exact decode_01069563 m landingPads
  · exact decode_02900713 m landingPads
  · exact decode_47c1 m compressed
  · exact decode_00e60023 m landingPads
  · exact decode_0605 m compressed
  · exact decode_01058693 m landingPads
  · exact decode_0006c703 m landingPads
  · exact decode_00e60023 m landingPads
  · exact decode_0685 m compressed
  · exact decode_0605 m compressed
  · exact decode_17fd m compressed
  · exact decode_fbed m compressed
  · exact decode_00089763 m landingPads
  · exact decode_4719 m compressed
  · exact decode_00e60023 m landingPads
  · exact decode_0605 m compressed
  · exact decode_a809 m compressed
  · exact decode_09100713 m landingPads
  · exact decode_00e60023 m landingPads
  · exact decode_4709 m compressed
  · exact decode_00e600a3 m landingPads
  · exact decode_0609 m compressed
  · exact decode_6598 m compressed
  · exact decode_00875793 m landingPads
  · exact decode_00f60023 m landingPads
  · exact decode_00e600a3 m landingPads
  · exact decode_0609 m compressed
  · exact decode_00088a63 m landingPads
  · exact decode_0cd00713 m landingPads
  · exact decode_00e60023 m landingPads
  · exact decode_470d m compressed
  · exact decode_00e600a3 m landingPads
  · exact decode_0609 m compressed
  · exact decode_8e09 m compressed
  · exact decode_1661 m compressed
  · exact decode_e110 m compressed
  · exact decode_4501 m compressed
  · exact decode_8082 m compressed

def lower (i : instruction) : instruction :=
  match i with
  | .C_MV (dst, src) =>
    match execute_C_MV dst src with
    | .ExecuteAs scalar => scalar
    | _ => i
  | .C_BNEZ (imm, src) =>
    match execute_C_BNEZ imm src with
    | .ExecuteAs scalar => scalar
    | _ => i
  | _ => Libp2p.VarintPut.RISCV64.lower i

#print axioms decoded_site
#print axioms encoding_at

end Libp2p.Observed.RISCV64
