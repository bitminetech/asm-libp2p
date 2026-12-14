import Models.ListOutboundARM64

namespace Libp2p.KeepOutbound.ARM64

open Arm64

abbrev Address := BitVec 64

def words : List (BitVec 32) :=
  [0xa9b97bfd, 0x910003fd, 0xa90153f3, 0xa9025bf5, 0xa90363f7, 0xa9046bf9,
   0xa90573fb, 0xaa0003f3, 0xaa0203fa, 0xa9405434, 0xf9400839, 0xeb15029f,
   0x9a953294, 0xd2800016, 0xd2800017, 0xeb1402ff, 0x54000162, 0xf90033f7,
   0xaa1303e0, 0x910183e1, 0xaa1a03e2, 0x9101a3e3, 0x97fffeb6, 0xf94037e0,
   0x8b0002d6, 0x910006f7, 0x17fffff5, 0xaa1403f7, 0xaa1403f8, 0xeb1902df,
   0x54000382, 0xeb1502ff, 0x54000342, 0xf90033f7, 0xaa1303e0, 0x910183e1,
   0xaa1a03e2, 0x9101a3e3, 0x97fffea6, 0xf94037e0, 0xb4000200, 0xb4000238,
   0xd1000718, 0xf90033f8, 0xaa1303e0, 0x910183e1, 0xaa1a03e2, 0x9101a3e3,
   0x97fffe9c, 0xf94037e0, 0xb5fffee0, 0xb8777a69, 0xb8787a6a, 0xb8387a69,
   0xb8377a6a, 0x910006d6, 0x910006f7, 0x17ffffe4, 0xd2800000, 0xa94573fb,
   0xa9446bf9, 0xa94363f7, 0xa9425bf5, 0xa94153f3, 0xa8c77bfd, 0xd65f03c0]

def instructions : List Instr := words.filterMap decode

theorem decode_words : words.map decode = instructions.map some := by
  decide +kernel

def program (base : Address) : Program := Program.ofWords base words [] noSyscalls

def outboundBase (base : Address) : Address := base - 1232

def atSite (base : Address) (i : Nat) : Address := base + BitVec.ofNat 64 (4 * i)

def HasImage (base : Address) (mem : Memory) : Prop :=
  (∀ i : Fin words.length,
    (atSite base i).toNat % 4 = 0 ∧ mem.canExec (atSite base i) 4 = true ∧
    mem.read32 (atSite base i) = words[i.val]) ∧
  Libp2p.ListOutbound.ARM64.HasImage (outboundBase base) mem

theorem fetch_instruction {base : Address} {memory : Memory}
    (loaded : HasImage base memory) (i : Fin words.length) :
    (program base).fetchMem memory (atSite base i) =
      some (instructions[i.val]'(by exact i.isLt)) := by
  obtain ⟨aligned, executable, word⟩ := loaded.1 i
  have decodes : decode words[i.val] = some (instructions[i.val]'(by exact i.isLt)) := by
    have atIndex := congrArg (fun list : List (Option Instr) => list[i.val]?) decode_words
    dsimp only at atIndex
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
      List.getElem?_eq_getElem (show i.val < instructions.length from i.isLt)] at atIndex
    exact Option.some.inj atIndex
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, aligned, executable, Bool.not_true, word,
    decodes, ne_eq, not_true_eq_false]

end Libp2p.KeepOutbound.ARM64
