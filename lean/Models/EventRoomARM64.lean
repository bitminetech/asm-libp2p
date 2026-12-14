import Arm64.Trusted.ISA.Semantics
import Models.EventRoomImage
import Proofs.Baseline

namespace Libp2p.EventRoom.ARM64

open Arm64

private abbrev r : BitVec 5 → Reg := .gpr

def words : List (BitVec 32) :=
  [0xf9400423, 0xf100607f, 0x54000161, 0xf9400024, 0xf942f005, 0x8b050005,
   0xf94000a6, 0xd10060c6, 0xf94008a7, 0xcb0700c6, 0xeb0400df, 0xda9f23e6,
   0x14000016, 0xf100107f, 0x540000a1, 0xf9400c26, 0xd37cecc6, 0x910100c6,
   0x14000010, 0xf100547f, 0x540000a1, 0xf9429c06, 0xd37cecc6, 0x910480c6,
   0x1400000a, 0xf100187f, 0x540000e0, 0xf1000c7f, 0x540000a0, 0xf100207f,
   0x54000060, 0xd2808006, 0x14000002, 0xd2880006, 0xf9000046, 0xd2800000,
   0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false (r 3) (.Offset .x1 8),
   .addSubImm .W64 .SUBS .xzr (r 3) 24 false,
   .bCond .NE 44,
   .ldr .W64 .X64 false (r 4) (.Offset .x1 0),
   .ldr .W64 .X64 false (r 5) (.Offset .x0 1504),
   .addSubShift .W64 .ADD (r 5) .x0 (r 5) .LSL 0,
   .ldr .W64 .X64 false (r 6) (.Offset (r 5) 0),
   .addSubImm .W64 .SUB (r 6) (r 6) 24 false,
   .ldr .W64 .X64 false (r 7) (.Offset (r 5) 16),
   .addSubShift .W64 .SUB (r 6) (r 6) (r 7) .LSL 0,
   .addSubShift .W64 .SUBS .xzr (r 6) (r 4) .LSL 0,
   .condSelect .W64 .CSINV (r 6) .xzr .xzr .CS,
   .b 88,
   .addSubImm .W64 .SUBS .xzr (r 3) 4 false,
   .bCond .NE 20,
   .ldr .W64 .X64 false (r 6) (.Offset .x1 24),
   .bitfield .W64 .UBFM (r 6) (r 6) 60 59,
   .addSubImm .W64 .ADD (r 6) (r 6) 64 false,
   .b 64,
   .addSubImm .W64 .SUBS .xzr (r 3) 21 false,
   .bCond .NE 20,
   .ldr .W64 .X64 false (r 6) (.Offset .x0 1336),
   .bitfield .W64 .UBFM (r 6) (r 6) 60 59,
   .addSubImm .W64 .ADD (r 6) (r 6) 288 false,
   .b 40,
   .addSubImm .W64 .SUBS .xzr (r 3) 6 false,
   .bCond .EQ 28,
   .addSubImm .W64 .SUBS .xzr (r 3) 3 false,
   .bCond .EQ 20,
   .addSubImm .W64 .SUBS .xzr (r 3) 8 false,
   .bCond .EQ 12,
   .moveWide .W64 .MOVZ (r 6) 1024 0,
   .b 8,
   .moveWide .W64 .MOVZ (r 6) 16384 0,
   .str .X64 (r 6) (.Offset (r 2) 0),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ret .lr]

theorem linkedWords : Discv5.Baseline.arm64Image words = armImage := by
  decide +kernel

theorem decode_words : words.map decode = instructions.map some := by
  decide +kernel

theorem instructionCount : instructions.length = words.length := by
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
      some ((instructions)[i.val]'(by rw [instructionCount]; exact i.isLt)) := by
  obtain ⟨aligned, executable, word⟩ := loaded i
  have decodes : decode (words)[i.val] = some ((instructions)[i.val]'(by rw [instructionCount]; exact i.isLt)) := by
    have atSite := congrArg (fun list : List (Option Instr) => list[i.val]?) (decode_words)
    dsimp only at atSite
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
      List.getElem?_eq_getElem (show i.val < (instructions).length by rw [instructionCount]; exact i.isLt)] at atSite
    exact Option.some.inj atSite
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, aligned, executable, Bool.not_true, word, decodes, ne_eq, not_true_eq_false]

end Libp2p.EventRoom.ARM64
