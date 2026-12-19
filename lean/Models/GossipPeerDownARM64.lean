import Arm64.Trusted.ISA.Semantics
import Reference.GossipPeerDown
import Models.HeapFreeARM64Contract

namespace Libp2p.GossipPeerDown.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9bc7bfd,0x910003fd,0x91002023,0x910e6004,0xf9400825,0xf9400c26,0xf9401027,0x8b060006,0x8b070007,0xf9000fe3,0xa90217e4,0xa9031fe6,0x97fffbe0,0xf94017e4,0xb4000484,0xa94307e0,0xf9400024,0xb4000344,0xf9400004,0x927f0084,0xb40000a4,0xf9400fe2,0xf94013e3,0x940007a1,0xa94307e0,0xf9400004,0x92400085,0xf9409c26,0xcb0500c6,0xf9009c26,0xd342fc84,0x92400085,0xf9409427,0xcb0500e7,0xf9009427,0xf900001f,0xf9400424,0xf9409025,0xaa060084,0xaa050084,0xaa070084,0xb5000044,0xf900003f,0x91010000,0x91072021,0xa90307e0,0xf94017e4,0xd1000484,0xf90017e4,0x17ffffdc,0xd2800000,0xa8c47bfd,0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-64)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .addSubImm .W64 .ADD .x3 .x1 8 false,
   .addSubImm .W64 .ADD .x4 .x0 920 false,
   .ldr .W64 .X64 false .x5 (.Offset .x1 16),
   .ldr .W64 .X64 false .x6 (.Offset .x1 24),
   .ldr .W64 .X64 false .x7 (.Offset .x1 32),
   .addSubShift .W64 .ADD .x6 .x0 .x6 .LSL 0,
   .addSubShift .W64 .ADD .x7 .x0 .x7 .LSL 0,
   .str .W64 .x3 (.Offset .sp 24),
   .stp .W64 .x4 .x5 (.Offset .sp 32),
   .stp .W64 .x6 .x7 (.Offset .sp 48),
   .bl (-4224),
   .ldr .W64 .X64 false .x4 (.Offset .sp 40),
   .cbz .W64 false .x4 144,
   .ldp .W64 false .x0 .x1 (.Offset .sp 48),
   .ldr .W64 .X64 false .x4 (.Offset .x1 0),
   .cbz .W64 false .x4 104,
   .ldr .W64 .X64 false .x4 (.Offset .x0 0),
   .logicalImm .W64 .AND .x4 .x4 2,
   .cbz .W64 false .x4 20,
   .ldr .W64 .X64 false .x2 (.Offset .sp 24),
   .ldr .W64 .X64 false .x3 (.Offset .sp 32),
   .bl 7812,
   .ldp .W64 false .x0 .x1 (.Offset .sp 48),
   .ldr .W64 .X64 false .x4 (.Offset .x0 0),
   .logicalImm .W64 .AND .x5 .x4 1,
   .ldr .W64 .X64 false .x6 (.Offset .x1 312),
   .addSubShift .W64 .SUB .x6 .x6 .x5 .LSL 0,
   .str .W64 .x6 (.Offset .x1 312),
   .bitfield .W64 .UBFM .x4 .x4 2 63,
   .logicalImm .W64 .AND .x5 .x4 1,
   .ldr .W64 .X64 false .x7 (.Offset .x1 296),
   .addSubShift .W64 .SUB .x7 .x7 .x5 .LSL 0,
   .str .W64 .x7 (.Offset .x1 296),
   .str .W64 .xzr (.Offset .x0 0),
   .ldr .W64 .X64 false .x4 (.Offset .x1 8),
   .ldr .W64 .X64 false .x5 (.Offset .x1 288),
   .logicalShift .W64 .ORR .x4 .x4 .x6 .LSL 0,
   .logicalShift .W64 .ORR .x4 .x4 .x5 .LSL 0,
   .logicalShift .W64 .ORR .x4 .x4 .x7 .LSL 0,
   .cbz .W64 true .x4 8,
   .str .W64 .xzr (.Offset .x1 0),
   .addSubImm .W64 .ADD .x0 .x0 64 false,
   .addSubImm .W64 .ADD .x1 .x1 456 false,
   .stp .W64 .x0 .x1 (.Offset .sp 48),
   .ldr .W64 .X64 false .x4 (.Offset .sp 40),
   .addSubImm .W64 .SUB .x4 .x4 1 false,
   .str .W64 .x4 (.Offset .sp 40),
   .b (-144),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ldp .W64 false .x29 .lr (.PostIndex .sp 64),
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

end Libp2p.GossipPeerDown.ARM64
