import Arm64.Trusted.ISA.Semantics
import Reference.ShellPollSet

namespace Libp2p.ShellPollSet.ARM64

open Arm64

/-- Linux and macOS share the POSIX words. Windows has an eight-byte socket. -/
def words (layout : Layout) : List (BitVec 32) :=
  match layout with
  | .posix => [0xf9400042, 0x8b020c63, 0xb9400004, 0xb9000064, 0x79400021,
               0x79000861, 0x79000c7f, 0xd2800000, 0xd65f03c0]
  | .windows => [0xf9400042, 0x8b021063, 0xf9400004, 0xf9000064, 0x79400021,
                 0x79001061, 0x7900147f, 0xd2800000, 0xd65f03c0]

def socketAccess (layout : Layout) : MemWidth :=
  if layout = .windows then .X64 else .W32

def instructions (layout : Layout) : List Instr :=
  [.ldr .W64 .X64 false .x2 (.Offset .x2 0),
   .addSubShift .W64 .ADD .x3 .x3 .x2 .LSL layout.shift,
   .ldr (if layout = .windows then .W64 else .W32) (socketAccess layout) false .x4 (.Offset .x0 0),
   .str (socketAccess layout) .x4 (.Offset .x3 0),
   .ldr .W32 .H16 false .x1 (.Offset .x1 0),
   .str .H16 .x1 (.Offset .x3 (BitVec.ofNat 64 (socketWidth layout))),
   .str .H16 .xzr (.Offset .x3 (BitVec.ofNat 64 layout.reventsOffset)),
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
      some ((instructions layout)[i.val]'(by cases layout <;> exact i.isLt)) := by
  obtain ⟨aligned, executable, word⟩ := loaded i
  have decodes : decode (words layout)[i.val] = some ((instructions layout)[i.val]'(by cases layout <;> exact i.isLt)) := by
    have atSite := congrArg (fun list : List (Option Instr) => list[i.val]?) (decode_words layout)
    dsimp only at atSite
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
      List.getElem?_eq_getElem (show i.val < (instructions layout).length by cases layout <;> exact i.isLt)] at atSite
    exact Option.some.inj atSite
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, aligned, executable, Bool.not_true, word, decodes, ne_eq, not_true_eq_false]

end Libp2p.ShellPollSet.ARM64
