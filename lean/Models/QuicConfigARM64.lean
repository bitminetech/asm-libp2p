import Arm64.Trusted.ISA.Semantics
import Reference.QuicConfig
import Models.HeapFreeARM64Contract

namespace Libp2p.QuicConfig.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xd2801803,0xf9000023,0xd2800023,0xf9000423,0xf9400403,0xf9000823,0xf9400803,0xf9000c23,0xf9400c03,0xf9001023,0xf9401003,0xf9001423,0xf9401403,0xf9001823,0xf9402c03,0xf9001c23,0xf9403003,0xf9002023,0xf9416403,0xf9002423,0xf9416803,0xf9002823,0xf9405c03,0xf9002c23,0xf9416c03,0xf9003023,0xf9417003,0xf9003423,0xf9417403,0xf9003823,0xf9417803,0xf9003c23,0xf9418003,0x91401063,0xf9004023,0xf9416003,0xd341fc63,0x92400063,0xf9004423,0xf9417c03,0xf9004823,0xf9004c3f,0xf900503f,0xf900543f,0xf900583f,0xf9005c3f,0xd2800000,0xd65f03c0]

def instructions : List Instr :=
  [.moveWide .W64 .MOVZ .x3 192 0,
   .str .X64 .x3 (.Offset .x1 0),
   .moveWide .W64 .MOVZ .x3 1 0,
   .str .X64 .x3 (.Offset .x1 8),
   .ldr .W64 .X64 false .x3 (.Offset .x0 8),
   .str .X64 .x3 (.Offset .x1 16),
   .ldr .W64 .X64 false .x3 (.Offset .x0 16),
   .str .X64 .x3 (.Offset .x1 24),
   .ldr .W64 .X64 false .x3 (.Offset .x0 24),
   .str .X64 .x3 (.Offset .x1 32),
   .ldr .W64 .X64 false .x3 (.Offset .x0 32),
   .str .X64 .x3 (.Offset .x1 40),
   .ldr .W64 .X64 false .x3 (.Offset .x0 40),
   .str .X64 .x3 (.Offset .x1 48),
   .ldr .W64 .X64 false .x3 (.Offset .x0 88),
   .str .X64 .x3 (.Offset .x1 56),
   .ldr .W64 .X64 false .x3 (.Offset .x0 96),
   .str .X64 .x3 (.Offset .x1 64),
   .ldr .W64 .X64 false .x3 (.Offset .x0 712),
   .str .X64 .x3 (.Offset .x1 72),
   .ldr .W64 .X64 false .x3 (.Offset .x0 720),
   .str .X64 .x3 (.Offset .x1 80),
   .ldr .W64 .X64 false .x3 (.Offset .x0 184),
   .str .X64 .x3 (.Offset .x1 88),
   .ldr .W64 .X64 false .x3 (.Offset .x0 728),
   .str .X64 .x3 (.Offset .x1 96),
   .ldr .W64 .X64 false .x3 (.Offset .x0 736),
   .str .X64 .x3 (.Offset .x1 104),
   .ldr .W64 .X64 false .x3 (.Offset .x0 744),
   .str .X64 .x3 (.Offset .x1 112),
   .ldr .W64 .X64 false .x3 (.Offset .x0 752),
   .str .X64 .x3 (.Offset .x1 120),
   .ldr .W64 .X64 false .x3 (.Offset .x0 768),
   .addSubImm .W64 .ADD .x3 .x3 4 true,
   .str .X64 .x3 (.Offset .x1 128),
   .ldr .W64 .X64 false .x3 (.Offset .x0 704),
   .bitfield .W64 .UBFM .x3 .x3 1 63,
   .logicalImm .W64 .AND .x3 .x3 1,
   .str .X64 .x3 (.Offset .x1 136),
   .ldr .W64 .X64 false .x3 (.Offset .x0 760),
   .str .X64 .x3 (.Offset .x1 144),
   .str .X64 .xzr (.Offset .x1 152),
   .str .X64 .xzr (.Offset .x1 160),
   .str .X64 .xzr (.Offset .x1 168),
   .str .X64 .xzr (.Offset .x1 176),
   .str .X64 .xzr (.Offset .x1 184),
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

end Libp2p.QuicConfig.ARM64
