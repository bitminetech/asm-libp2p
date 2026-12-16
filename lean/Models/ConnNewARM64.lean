import Arm64.Trusted.ISA.Semantics
import Reference.ConnNew

namespace Libp2p.ConnNew.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9bb7bfd, 0x910003fd, 0xa90107e0, 0xf90013e2, 0xaa0003e1, 0xf9428823, 0xf9428c24, 0xa90293e3, 0xd280d203, 0xf9001fe3, 0x9100a3e0, 0x97ffa2b9, 0xf94013e2, 0xf9400043, 0xb40004c3, 0xa94107e0, 0xf9400024, 0xf276009f, 0x54000281, 0xd2a00024, 0x91004084, 0xf90023e4, 0x910103e1, 0x910123e2, 0x97ffffa8, 0xa94107e0, 0xf94013e2, 0xf9400043, 0xf94027e5, 0xb50000e5, 0x8b030003, 0xf9400064, 0x92407c84, 0xf9000064, 0xf900005f, 0x14000011, 0x8b030006, 0xf90040c5, 0x8b030003, 0xa9401424, 0xf9000464, 0x92800004, 0xf9000864, 0xf902f864, 0xf902dc64, 0xf9030464, 0xf9416006, 0x8b0600a5, 0xf9002065, 0xf9431804, 0x91000484, 0xf9031804, 0xd2800000, 0xa8c57bfd, 0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-80)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .stp .W64 .x0 .x1 (.Offset .sp 16),
   .str .X64 .x2 (.Offset .sp 32),
   .logicalShift .W64 .ORR .x1 .xzr .x0 .LSL 0,
   .ldr .W64 .X64 false .x3 (.Offset .x1 1296),
   .ldr .W64 .X64 false .x4 (.Offset .x1 1304),
   .stp .W64 .x3 .x4 (.Offset .sp 40),
   .moveWide .W64 .MOVZ .x3 1680 0,
   .str .X64 .x3 (.Offset .sp 56),
   .addSubImm .W64 .ADD .x0 .sp 40 false,
   .bl (-95516),
   .ldr .W64 .X64 false .x2 (.Offset .sp 32),
   .ldr .W64 .X64 false .x3 (.Offset .x2 0),
   .cbz .W64 false .x3 152,
   .ldp .W64 false .x0 .x1 (.Offset .sp 16),
   .ldr .W64 .X64 false .x4 (.Offset .x1 0),
   .logicalImm .W64 .ANDS .xzr .x4 1024,
   .bCond .NE 80,
   .moveWide .W64 .MOVZ .x4 1 16,
   .addSubImm .W64 .ADD .x4 .x4 16 false,
   .str .X64 .x4 (.Offset .sp 64),
   .addSubImm .W64 .ADD .x1 .sp 64 false,
   .addSubImm .W64 .ADD .x2 .sp 72 false,
   .bl (-352),
   .ldp .W64 false .x0 .x1 (.Offset .sp 16),
   .ldr .W64 .X64 false .x2 (.Offset .sp 32),
   .ldr .W64 .X64 false .x3 (.Offset .x2 0),
   .ldr .W64 .X64 false .x5 (.Offset .sp 72),
   .cbz .W64 true .x5 28,
   .addSubShift .W64 .ADD .x3 .x0 .x3 .LSL 0,
   .ldr .W64 .X64 false .x4 (.Offset .x3 0),
   .logicalImm .W64 .AND .x4 .x4 0xffffffff,
   .str .X64 .x4 (.Offset .x3 0),
   .str .X64 .xzr (.Offset .x2 0),
   .b 68,
   .addSubShift .W64 .ADD .x6 .x0 .x3 .LSL 0,
   .str .X64 .x5 (.Offset .x6 128),
   .addSubShift .W64 .ADD .x3 .x0 .x3 .LSL 0,
   .ldp .W64 false .x4 .x5 (.Offset .x1 0),
   .str .X64 .x4 (.Offset .x3 8),
   .moveWide .W64 .MOVN .x4 0 0,
   .str .X64 .x4 (.Offset .x3 16),
   .str .X64 .x4 (.Offset .x3 1520),
   .str .X64 .x4 (.Offset .x3 1464),
   .str .X64 .x4 (.Offset .x3 1544),
   .ldr .W64 .X64 false .x6 (.Offset .x0 704),
   .addSubShift .W64 .ADD .x5 .x5 .x6 .LSL 0,
   .str .X64 .x5 (.Offset .x3 64),
   .ldr .W64 .X64 false .x4 (.Offset .x0 1584),
   .addSubImm .W64 .ADD .x4 .x4 1 false,
   .str .X64 .x4 (.Offset .x0 1584),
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

end Libp2p.ConnNew.ARM64
