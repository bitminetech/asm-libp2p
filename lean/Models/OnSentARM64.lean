import Models.ConnARM64

namespace Libp2p.OnSent.ARM64

open Arm64

abbrev Word := BitVec 64

def conn (base : Word) : Word := base - 26480

def slot (base : Word) : Word := conn base - 80

instance connectionPlacement : Conn.ARM64.Placement :=
  ⟨-80, by decide +kernel⟩

def words : List (BitVec 32) :=
  [0xa9bd7bfd, 0x910003fd, 0xa90107e0, 0x91004021, 0x910083e2,
   0x97ffe61f, 0xf94013e8, 0xb4000168, 0xa94107e0, 0x8b080008,
   0xf9404909, 0xf9400c2a, 0xeb09015f, 0x9a89314a, 0xcb0a0129,
   0xf9004909, 0xd2800000, 0x14000002, 0xd2800040, 0xa8c37bfd, 0xd65f03c0]

def site (base : Word) (i : Nat) : Word := base + BitVec.ofNat 64 (4 * i)

def program (base : Word) : Program := Program.ofWords base words

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-48)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .stp .W64 .x0 .x1 (.Offset .sp 16),
   .addSubImm .W64 .ADD .x1 .x1 16 false,
   .addSubImm .W64 .ADD .x2 .sp 32 false,
   .bl (-26500), .ldr .W64 .X64 false .x8 (.Offset .sp 32),
   .cbz .W64 false .x8 44,
   .ldp .W64 false .x0 .x1 (.Offset .sp 16),
   .addSubShift .W64 .ADD .x8 .x0 .x8 .LSL 0,
   .ldr .W64 .X64 false .x9 (.Offset .x8 144),
   .ldr .W64 .X64 false .x10 (.Offset .x1 24),
   .addSubShift .W64 .SUBS .xzr .x10 .x9 .LSL 0,
   .condSelect .W64 .CSEL .x10 .x10 .x9 .CC,
   .addSubShift .W64 .SUB .x9 .x9 .x10 .LSL 0,
   .str .X64 .x9 (.Offset .x8 144),
   .moveWide .W64 .MOVZ .x0 0 0,
   .b 8, .moveWide .W64 .MOVZ .x0 2 0,
   .ldp .W64 false .x29 .lr (.PostIndex .sp 48), .ret .lr]

theorem image_decode : words.map decode = instructions.map some := by decide +kernel

def HasImage (base : Word) (memory : Memory) : Prop :=
  ∀ i : Fin 21, (site base i).toNat % 4 = 0 ∧ memory.canExec (site base i) 4 = true ∧
    memory.read32 (site base i) = words[i.val]!

theorem fetch {base : Word} {memory : Memory} (image : HasImage base memory) (i : Fin 21) :
    (program base).fetchMem memory (site base i) = some instructions[i.val]! := by
  obtain ⟨aligned, exec, bytes⟩ := image i
  have atSite := congrArg (fun is : List (Option Instr) => is[i.val]?) image_decode
  have wi : i.val < words.length := i.isLt
  have ii : i.val < instructions.length := i.isLt
  simp only [List.getElem?_map, List.getElem?_eq_getElem wi, List.getElem?_eq_getElem ii,
    Option.map_some] at atSite
  have decoded : decode words[i.val]! = some instructions[i.val]! := by
    simpa only [getElem!_pos, wi, ii] using Option.some.inj atSite
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, aligned, exec, Bool.not_true, bytes, decoded,
    ne_eq, not_true_eq_false]

theorem call_edge (base : Word) : site base 5 + (-26500#64) = conn base := by
  change base + 20#64 + (-26500#64) = base - 26480#64
  rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rfl

end Libp2p.OnSent.ARM64
