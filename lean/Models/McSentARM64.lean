import Arm64.Trusted.ISA.Semantics
import Reference.McSent

namespace Libp2p.McSent.ARM64

open Arm64

private abbrev r : BitVec 5 → Reg := .gpr

def words : List (BitVec 32) :=
  [0xaa0203e9, 0xa9401c21, 0xd345fc22, 0x92401023, 0xd37ff863, 0x91014004,
   0xf8627885, 0x9ac324a6, 0x924004c6, 0xf1000cff, 0xd2800068, 0x9a8830e7,
   0xd2800000, 0xeb0700df, 0x540000c2, 0xd2800028, 0x9ac32108, 0x8b0800a5,
   0xf8227885, 0xd2800020, 0xf9000120, 0xd2800000, 0xd65f03c0]

def instructions : List Instr :=
  [.logicalShift .W64 .ORR (r 9) .xzr .x2 .LSL 0,
   .ldp .W64 false .x1 (r 7) (.Offset .x1 0),
   .bitfield .W64 .UBFM .x2 .x1 5 63,
   .logicalImm .W64 .AND .x3 .x1 31,
   .bitfield .W64 .UBFM .x3 .x3 63 62,
   .addSubImm .W64 .ADD .x4 .x0 80 false,
   .ldr .W64 .X64 false .x5 (.RegOffset .x4 .x2 .UXTX 3),
   .dataProc2 .W64 .LSRV .x6 .x5 .x3,
   .logicalImm .W64 .AND .x6 .x6 3,
   .addSubImm .W64 .SUBS .xzr (r 7) 3 false,
   .moveWide .W64 .MOVZ (r 8) 3 0,
   .condSelect .W64 .CSEL (r 7) (r 7) (r 8) .CC,
   .moveWide .W64 .MOVZ .x0 0 0,
   .addSubShift .W64 .SUBS .xzr .x6 (r 7) .LSL 0,
   .bCond .CS 24,
   .moveWide .W64 .MOVZ (r 8) 1 0,
   .dataProc2 .W64 .LSLV (r 8) (r 8) .x3,
   .addSubShift .W64 .ADD .x5 .x5 (r 8) .LSL 0,
   .str .X64 .x5 (.RegOffset .x4 .x2 .UXTX 3),
   .moveWide .W64 .MOVZ .x0 1 0,
   .str .X64 .x0 (.Offset (r 9) 0),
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

end Libp2p.McSent.ARM64
