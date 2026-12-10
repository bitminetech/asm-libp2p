import Arm64.Trusted.ISA.Semantics

namespace Libp2p.VarintLength.ARM64

open Arm64

/-- ARM64 words from the local leaf. Artifact correspondence is a separate obligation. -/
def words : List (BitVec 32) :=
  [0xf9400002, 0xd2800023, 0xf102005f, 0x54000083, 0xd347fc42,
   0x91000463, 0x17fffffc, 0xf9000023, 0xd2800000, 0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 0) 0),
   .moveWide .W64 .MOVZ (.gpr 3) 1 0,
   .addSubImm .W64 .SUBS .xzr (.gpr 2) 128 false,
   .bCond .CC 16,
   .bitfield .W64 .UBFM (.gpr 2) (.gpr 2) 7 63,
   .addSubImm .W64 .ADD (.gpr 3) (.gpr 3) 1 false,
   .b 0xfffffffffffffff0,
   .str .X64 (.gpr 3) (.Offset (.gpr 1) 0),
   .moveWide .W64 .MOVZ (.gpr 0) 0 0,
   .ret (.gpr 30)]

def program (base : BitVec 64) : Program := Program.ofWords base words

/-- The linked image is executable and readable at each instruction address. -/
def ImageLoaded (base : BitVec 64) (memory : Memory) : Prop :=
  ∀ index : Fin 10,
    let pc := base + BitVec.ofNat 64 (4 * index.val)
    pc.toNat % 4 = 0 ∧ memory.canExec pc 4 = true ∧ memory.read32 pc = words[index.val]!

/-- Exact-length version of the pinned model's reflexive-transitive step relation. -/
inductive StepsN (p : Program) : Nat → State → State → Prop
  | refl (state) : StepsN p 0 state state
  | step {n a b c} : Step p a b → StepsN p n b c → StepsN p (n + 1) a c

theorem image_decode : words.map decode = instructions.map some := by
  decide +kernel

end Libp2p.VarintLength.ARM64
