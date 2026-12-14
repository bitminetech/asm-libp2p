import Arm64.Trusted.ISA.Semantics
import Reference.PromiseDropPeer

namespace Libp2p.PromiseDropPeer.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9400025, 0xf942d001, 0x8b010001, 0xd2808002, 0x92800003,
   0xb4000102, 0xf9400024, 0xeb05009f, 0x54000041, 0xf9000023,
   0x9100e021, 0xd1000442, 0x17fffff9, 0xd2800000, 0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false .x5 (.Offset .x1 0),
   .ldr .W64 .X64 false .x1 (.Offset .x0 1440),
   .addSubShift .W64 .ADD .x1 .x0 .x1 .LSL 0,
   .moveWide .W64 .MOVZ .x2 1024 0,
   .moveWide .W64 .MOVN .x3 0 0,
   .cbz .W64 false .x2 32,
   .ldr .W64 .X64 false .x4 (.Offset .x1 0),
   .addSubShift .W64 .SUBS .xzr .x4 .x5 .LSL 0,
   .bCond .NE 8,
   .str .X64 .x3 (.Offset .x1 0),
   .addSubImm .W64 .ADD .x1 .x1 56 false,
   .addSubImm .W64 .SUB .x2 .x2 1 false,
   .b (-28),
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

end Libp2p.PromiseDropPeer.ARM64
