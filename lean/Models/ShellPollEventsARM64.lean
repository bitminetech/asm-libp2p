import Arm64.Trusted.ISA.Semantics
import Reference.ShellPollEvents

namespace Libp2p.ShellPollEvents.ARM64

open Arm64

/-- Linux and macOS share the POSIX words. The Windows image changes the layout operands. -/
def words (layout : Layout) : List (BitVec 32) :=
  [0xf9400000, if layout = .windows then 0x8b001021 else 0x8b000c21,
   if layout = .windows then 0x79401420 else 0x79400c20,
   0xf9000040, 0xd2800000, 0xd65f03c0]

def instructions (layout : Layout) : List Instr :=
  [.ldr .W64 .X64 false .x0 (.Offset .x0 0),
   .addSubShift .W64 .ADD .x1 .x1 .x0 .LSL layout.shift,
   .ldr .W32 .H16 false .x0 (.Offset .x1 (BitVec.ofNat 64 layout.reventsOffset)),
   .str .X64 .x0 (.Offset .x2 0),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ret .lr]

theorem decode_words (layout : Layout) : (words layout).map decode = (instructions layout).map some := by
  cases layout <;> decide +kernel

def program (layout : Layout) (base : BitVec 64) : Program :=
  Program.ofWords base (words layout) [] noSyscalls

def HasImage (layout : Layout) (base : BitVec 64) (memory : Memory) : Prop :=
  ∀ i : Fin (words layout).length,
    let address := base + BitVec.ofNat 64 (4 * i.val)
    address.toNat % 4 = 0 ∧ memory.canExec address 4 = true ∧
    memory.read32 address = (words layout)[i.val]

theorem fetch_instruction {layout : Layout} {base : BitVec 64} {memory : Memory}
    (loaded : HasImage layout base memory) (i : Fin (words layout).length) :
    (program layout base).fetchMem memory (base + BitVec.ofNat 64 (4 * i.val)) =
      some ((instructions layout)[i.val]'(by exact i.isLt)) := by
  obtain ⟨aligned, executable, word⟩ := loaded i
  have decodes : decode (words layout)[i.val] = some ((instructions layout)[i.val]'(by exact i.isLt)) := by
    have atSite := congrArg (fun list : List (Option Instr) => list[i.val]?) (decode_words layout)
    dsimp only at atSite
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
      List.getElem?_eq_getElem (show i.val < (instructions layout).length from i.isLt)] at atSite
    exact Option.some.inj atSite
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, aligned, executable, Bool.not_true, word, decodes, ne_eq, not_true_eq_false]

end Libp2p.ShellPollEvents.ARM64
