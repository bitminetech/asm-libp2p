import Arm64.Trusted.ISA.Semantics
import Reference.PBBytes
import Models.HeapFreeARM64Contract

namespace Libp2p.PBBytes.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9400804,0x8b040021,0xf9400c04,0x8b040042,0xaa0203e4,0xf9400005,0xd37df0a5,0x910008a5,0xf10200bf,0x540000c3,0xb27900a6,0x39000086,0x91000484,0xd347fca5,0x17fffffa,0x39000085,0x91000484,0xf9400405,0xf10200bf,0x540000c3,0xb27900a6,0x39000086,0x91000484,0xd347fca5,0x17fffffa,0x39000085,0x91000484,0xf9400405,0xb40000e5,0x39400026,0x39000086,0x91000421,0x91000484,0xd10004a5,0x17fffffa,0xcb020084,0xf9000064,0xd2800000,0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false .x4 (.Offset .x0 16),
   .addSubShift .W64 .ADD .x1 .x1 .x4 .LSL 0,
   .ldr .W64 .X64 false .x4 (.Offset .x0 24),
   .addSubShift .W64 .ADD .x2 .x2 .x4 .LSL 0,
   .logicalShift .W64 .ORR .x4 .xzr .x2 .LSL 0,
   .ldr .W64 .X64 false .x5 (.Offset .x0 0),
   .bitfield .W64 .UBFM .x5 .x5 61 60,
   .addSubImm .W64 .ADD .x5 .x5 2 false,
   .addSubImm .W64 .SUBS .xzr .x5 128 false,
   .bCond .CC 24,
   .logicalImm .W64 .ORR .x6 .x5 128,
   .str .B8 .x6 (.Offset .x4 0),
   .addSubImm .W64 .ADD .x4 .x4 1 false,
   .bitfield .W64 .UBFM .x5 .x5 7 63,
   .b (-24),
   .str .B8 .x5 (.Offset .x4 0),
   .addSubImm .W64 .ADD .x4 .x4 1 false,
   .ldr .W64 .X64 false .x5 (.Offset .x0 8),
   .addSubImm .W64 .SUBS .xzr .x5 128 false,
   .bCond .CC 24,
   .logicalImm .W64 .ORR .x6 .x5 128,
   .str .B8 .x6 (.Offset .x4 0),
   .addSubImm .W64 .ADD .x4 .x4 1 false,
   .bitfield .W64 .UBFM .x5 .x5 7 63,
   .b (-24),
   .str .B8 .x5 (.Offset .x4 0),
   .addSubImm .W64 .ADD .x4 .x4 1 false,
   .ldr .W64 .X64 false .x5 (.Offset .x0 8),
   .cbz .W64 false .x5 28,
   .ldr .W32 .B8 false .x6 (.Offset .x1 0),
   .str .B8 .x6 (.Offset .x4 0),
   .addSubImm .W64 .ADD .x1 .x1 1 false,
   .addSubImm .W64 .ADD .x4 .x4 1 false,
   .addSubImm .W64 .SUB .x5 .x5 1 false,
   .b (-24),
   .addSubShift .W64 .SUB .x4 .x4 .x2 .LSL 0,
   .str .X64 .x4 (.Offset .x3 0),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ret .lr]

theorem decode_words : (words).map decode = (instructions).map some := by
  decide +kernel

def program (base : BitVec 64) : Program :=
  Program.ofWords base (words) [] noSyscalls

def HasImage (base : BitVec 64) (memory : Memory) : Prop :=
  ∀ i : Fin (words).length,
    let address := base + BitVec.ofNat 64 (4 * i.val)
    address.toNat % 4 = 0 ∧ memory.canExec address 4 = true ∧
    memory.read32 address = (words)[i.val]

theorem fetch_instruction {base : BitVec 64} {memory : Memory}
    (loaded : HasImage base memory) (i : Fin (words).length) :
    (program base).fetchMem memory (base + BitVec.ofNat 64 (4 * i.val)) =
      some ((instructions)[i.val]'(by exact i.isLt)) := by
  obtain ⟨aligned, executable, word⟩ := loaded i
  have decodes : decode (words)[i.val] = some ((instructions)[i.val]'(by exact i.isLt)) := by
    have atSite := congrArg (fun list : List (Option Instr) => list[i.val]?) (decode_words)
    dsimp only at atSite
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
      List.getElem?_eq_getElem (show i.val < (instructions).length by exact i.isLt)] at atSite
    exact Option.some.inj atSite
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, aligned, executable, Bool.not_true, word, decodes, ne_eq, not_true_eq_false]

end Libp2p.PBBytes.ARM64
