import Arm64.Trusted.ISA.Semantics
import Reference.PeerDown
import Models.HeapFreeARM64Contract

namespace Libp2p.PeerDown.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9ba7bfd,0x910003fd,0xa90107e0,0xf9401423,0x8b030003,0xa9020fe2,0x97ffde9e,0xd2800a04,0xd2800105,0xa90317e4,0xf94013e0,0x9100c3e1,0x97ffa97c,0xb5000280,0xa94207e2,0xf9400843,0x8b030042,0xd100e042,0xf9400fe3,0xf9400063,0xf9400024,0xd3607c84,0x8b030084,0xf9400825,0xa9011444,0xd2800603,0xa9030fff,0xa9047fe3,0xa90517ff,0x9100c3e0,0x91006021,0x91008042,0x97ffa7ac,0xa94107e0,0xf94017e2,0x92800003,0xf9000443,0xa9050c43,0xf941cc03,0xf941ec04,0xb4000183,0xb4000164,0xf9400423,0x8b040063,0xf9004c43,0xf9400043,0x91000463,0x92407c63,0xd2c00044,0x8b040063,0xf9000043,0x14000007,0xa9411023,0xd37df063,0xf9001be3,0x8b040001,0x9100c3e0,0x97ffc74f,0xd2800000,0xa8c67bfd,0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-96)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .stp .W64 .x0 .x1 (.Offset .sp 16),
   .ldr .W64 .X64 false .x3 (.Offset .x1 40),
   .addSubShift .W64 .ADD .x3 .x0 .x3 .LSL 0,
   .stp .W64 .x2 .x3 (.Offset .sp 32),
   .bl (-34184),
   .moveWide .W64 .MOVZ .x4 80 0,
   .moveWide .W64 .MOVZ .x5 8 0,
   .stp .W64 .x4 .x5 (.Offset .sp 48),
   .ldr .W64 .X64 false .x0 (.Offset .sp 32),
   .addSubImm .W64 .ADD .x1 .sp 48 false,
   .bl (-88592),
   .cbz .W64 true .x0 80,
   .ldp .W64 false .x2 .x1 (.Offset .sp 32),
   .ldr .W64 .X64 false .x3 (.Offset .x2 16),
   .addSubShift .W64 .ADD .x2 .x2 .x3 .LSL 0,
   .addSubImm .W64 .SUB .x2 .x2 56 false,
   .ldr .W64 .X64 false .x3 (.Offset .sp 24),
   .ldr .W64 .X64 false .x3 (.Offset .x3 0),
   .ldr .W64 .X64 false .x4 (.Offset .x1 0),
   .bitfield .W64 .UBFM .x4 .x4 32 31,
   .addSubShift .W64 .ADD .x4 .x4 .x3 .LSL 0,
   .ldr .W64 .X64 false .x5 (.Offset .x1 16),
   .stp .W64 .x4 .x5 (.Offset .x2 16),
   .moveWide .W64 .MOVZ .x3 48 0,
   .stp .W64 .xzr .x3 (.Offset .sp 48),
   .stp .W64 .x3 .xzr (.Offset .sp 64),
   .stp .W64 .xzr .x5 (.Offset .sp 80),
   .addSubImm .W64 .ADD .x0 .sp 48 false,
   .addSubImm .W64 .ADD .x1 .x1 24 false,
   .addSubImm .W64 .ADD .x2 .x2 32 false,
   .bl (-90448),
   .ldp .W64 false .x0 .x1 (.Offset .sp 16),
   .ldr .W64 .X64 false .x2 (.Offset .sp 40),
   .moveWide .W64 .MOVN .x3 0 0,
   .str .W64 .x3 (.Offset .x2 8),
   .stp .W64 .x3 .x3 (.Offset .x2 80),
   .ldr .W64 .X64 false .x3 (.Offset .x0 920),
   .ldr .W64 .X64 false .x4 (.Offset .x0 984),
   .cbz .W64 false .x3 48,
   .cbz .W64 false .x4 44,
   .ldr .W64 .X64 false .x3 (.Offset .x1 8),
   .addSubShift .W64 .ADD .x3 .x3 .x4 .LSL 0,
   .str .W64 .x3 (.Offset .x2 152),
   .ldr .W64 .X64 false .x3 (.Offset .x2 0),
   .addSubImm .W64 .ADD .x3 .x3 1 false,
   .logicalImm .W64 .AND .x3 .x3 4294967295,
   .moveWide .W64 .MOVZ .x4 2 32,
   .addSubShift .W64 .ADD .x3 .x3 .x4 .LSL 0,
   .str .W64 .x3 (.Offset .x2 0),
   .b (28),
   .ldp .W64 false .x3 .x4 (.Offset .x1 16),
   .bitfield .W64 .UBFM .x3 .x3 61 60,
   .str .W64 .x3 (.Offset .sp 48),
   .addSubShift .W64 .ADD .x1 .x0 .x4 .LSL 0,
   .addSubImm .W64 .ADD .x0 .sp 48 false,
   .bl (-58052),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ldp .W64 false .x29 .lr (.PostIndex .sp 96),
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

end Libp2p.PeerDown.ARM64
