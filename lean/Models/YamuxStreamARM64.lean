import Arm64.Trusted.ISA.Semantics
import Reference.YamuxStream

namespace Libp2p.YamuxStream.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9bb7bfd, 0x910003fd, 0xa90107e0, 0xf90013e2, 0xf9400023, 0x8b030003, 0xf90023e3, 0xf942f864, 0xf90017e4, 0xf9400424, 0xf9001be4, 0xf9400824, 0xf9001fe4, 0x9100a3e1, 0x97fffef6, 0xf94013e2, 0xf9400043, 0xf9401fe4, 0xb40000e4, 0xb5000543, 0xf9001fff, 0xf9400be0, 0x9100a3e1, 0x97fffeed, 0x14000025, 0xb5000443, 0xf94023e3, 0xf9400464, 0xf9401be5, 0xca050084, 0x92400084, 0xb4000384, 0xf9430064, 0xf104009f, 0x54000282, 0x91000484, 0xf90027e4, 0xf9400be0, 0xf9400fe1, 0xf9400024, 0xf90017e4, 0x9100a3e1, 0x97fff7fa, 0xf94013e2, 0xf9400043, 0xb4000123, 0xf9400be0, 0x8b030003, 0xd2800084, 0xf9000c64, 0xf94023e3, 0xf94027e4, 0xf9030064, 0x14000008, 0xf94023e0, 0x91198000, 0x9100c3e1, 0x97fffee3, 0x14000003, 0x92800004, 0xf9000044, 0xd2800000, 0xa8c57bfd, 0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-80)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .stp .W64 .x0 .x1 (.Offset .sp 16),
   .str .X64 .x2 (.Offset .sp 32),
   .ldr .W64 .X64 false .x3 (.Offset .x1 0),
   .addSubShift .W64 .ADD .x3 .x0 .x3 .LSL 0,
   .str .X64 .x3 (.Offset .sp 64),
   .ldr .W64 .X64 false .x4 (.Offset .x3 1520),
   .str .X64 .x4 (.Offset .sp 40),
   .ldr .W64 .X64 false .x4 (.Offset .x1 8),
   .str .X64 .x4 (.Offset .sp 48),
   .ldr .W64 .X64 false .x4 (.Offset .x1 16),
   .str .X64 .x4 (.Offset .sp 56),
   .addSubImm .W64 .ADD .x1 .sp 40 false,
   .bl (-1064),
   .ldr .W64 .X64 false .x2 (.Offset .sp 32),
   .ldr .W64 .X64 false .x3 (.Offset .x2 0),
   .ldr .W64 .X64 false .x4 (.Offset .sp 56),
   .cbz .W64 false .x4 28,
   .cbz .W64 true .x3 168,
   .str .X64 .xzr (.Offset .sp 56),
   .ldr .W64 .X64 false .x0 (.Offset .sp 16),
   .addSubImm .W64 .ADD .x1 .sp 40 false,
   .bl (-1100),
   .b 148,
   .cbz .W64 true .x3 136,
   .ldr .W64 .X64 false .x3 (.Offset .sp 64),
   .ldr .W64 .X64 false .x4 (.Offset .x3 8),
   .ldr .W64 .X64 false .x5 (.Offset .sp 48),
   .logicalShift .W64 .EOR .x4 .x4 .x5 .LSL 0,
   .logicalImm .W64 .AND .x4 .x4 1,
   .cbz .W64 false .x4 112,
   .ldr .W64 .X64 false .x4 (.Offset .x3 1536),
   .addSubImm .W64 .SUBS .xzr .x4 256 false,
   .bCond .CS 80,
   .addSubImm .W64 .ADD .x4 .x4 1 false,
   .str .X64 .x4 (.Offset .sp 72),
   .ldr .W64 .X64 false .x0 (.Offset .sp 16),
   .ldr .W64 .X64 false .x1 (.Offset .sp 24),
   .ldr .W64 .X64 false .x4 (.Offset .x1 0),
   .str .X64 .x4 (.Offset .sp 40),
   .addSubImm .W64 .ADD .x1 .sp 40 false,
   .bl (-8216),
   .ldr .W64 .X64 false .x2 (.Offset .sp 32),
   .ldr .W64 .X64 false .x3 (.Offset .x2 0),
   .cbz .W64 false .x3 36,
   .ldr .W64 .X64 false .x0 (.Offset .sp 16),
   .addSubShift .W64 .ADD .x3 .x0 .x3 .LSL 0,
   .moveWide .W64 .MOVZ .x4 4 0,
   .str .X64 .x4 (.Offset .x3 24),
   .ldr .W64 .X64 false .x3 (.Offset .sp 64),
   .ldr .W64 .X64 false .x4 (.Offset .sp 72),
   .str .X64 .x4 (.Offset .x3 1536),
   .b 32,
   .ldr .W64 .X64 false .x0 (.Offset .sp 64),
   .addSubImm .W64 .ADD .x0 .x0 1632 false,
   .addSubImm .W64 .ADD .x1 .sp 48 false,
   .bl (-1140),
   .b 12,
   .moveWide .W64 .MOVN .x4 0 0,
   .str .X64 .x4 (.Offset .x2 0),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ldp .W64 false .x29 .lr (.PostIndex .sp 80),
   .ret .lr]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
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

end Libp2p.YamuxStream.ARM64
