import X86.Semantics
import Reference.SeenFind
import Models.IdxFindX86_64Contract

namespace Libp2p.SeenFind.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x48,0x83,0xec,0x18], ⟨.bin .sub .q (.reg .rsp) (.imm 24), 4⟩),
   ([0x48,0x89,0x34,0x24], ⟨.mov .q (.mem {base := some .rsp}) (.reg .rsi), 4⟩),
   ([0x48,0x89,0x54,0x24,0x08], ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rdx), 5⟩),
   ([0xe8,0x7e,0xff,0xff,0xff], ⟨.call (.rel (-130)), 5⟩),
   ([0x48,0x8b,0x34,0x24], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp}), 4⟩),
   ([0x48,0x8b,0x54,0x24,0x08], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 8}), 5⟩),
   ([0x48,0x8b,0x0a], ⟨.mov .q (.reg .rcx) (.mem {base := some .rdx}), 3⟩),
   ([0x4c,0x8b,0x46,0x18], ⟨.mov .q (.reg .r8) (.mem {base := some .rsi, disp := 24}), 4⟩),
   ([0x4c,0x0f,0xaf,0xc1], ⟨.imulr .q .r8 (.reg .rcx) none, 4⟩),
   ([0x4c,0x03,0x46,0x10], ⟨.bin .add .q (.reg .r8) (.mem {base := some .rsi, disp := 16}), 4⟩),
   ([0x48,0x83,0xf9,0xff], ⟨.bin .cmp .q (.reg .rcx) (.imm (-1)), 4⟩),
   ([0x4c,0x0f,0x44,0xc0], ⟨.cmov .e .q .r8 (.reg .rax), 4⟩),
   ([0x4c,0x89,0x02], ⟨.mov .q (.mem {base := some .rdx}) (.reg .r8), 3⟩),
   ([0x48,0x83,0xc4,0x18], ⟨.bin .add .q (.reg .rsp) (.imm 24), 4⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 4, 8, 13, 18, 22, 27, 30, 34, 38, 42, 46, 50, 53, 57]
def instructions : List Instr := (sites).map Prod.snd

/-- Match only complete encodings in this program's scoped decode table. -/
def decode (bytes : List UInt8) : Option Instr :=
  ((sites).find? fun site => bytes.take site.1.length == site.1).map Prod.snd

theorem image_decode :
    (offsets).map (fun offset => decode ((image).drop offset)) = (instructions).map some := by
  decide +kernel

def memoryImage (base : Val) (mem : Mem) : List UInt8 :=
  (List.range (image).length).map fun i => UInt8.ofBitVec (mem.read (base + BitVec.ofNat 64 i))

def ImageLoaded (base : Val) (mem : Mem) : Prop := memoryImage base mem = image

def fetch (base : Val) (s : Cpu) : Option Instr :=
  let offset := (s.rip - base).toNat
  if offset ∈ offsets then decode ((memoryImage base s.mem).drop offset) else none

theorem encoded_extents :
    ((offsets).zip (instructions)).map (fun site => site.1 + site.2.len) =
      (offsets).drop 1 ++ [(image).length] := by decide +kernel

theorem fetch_site (base : Val) (s : Cpu) (i : Nat) (endImage : i < (offsets).length)
    (loaded : ImageLoaded base s.mem) (pc : s.rip = base + BitVec.ofNat 64 (offsets)[i]) :
    fetch base s = some (instructions)[i]! := by
  have inside : ∀ offset ∈ offsets, offset < 2^64 := by decide +kernel
  have member : (offsets)[i] ∈ offsets := List.getElem_mem endImage
  have byteOffset : (s.rip - base).toNat = (offsets)[i] := by
    rw [pc, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (inside _ member)]
  have decoded := congrArg (fun is : List (Option Instr) => is[i]?) (image_decode)
  have fit : i < (instructions).length := endImage
  simp only [List.getElem?_map, List.getElem?_eq_getElem endImage, List.getElem?_eq_getElem fit,
    Option.map_some] at decoded
  unfold fetch
  rw [byteOffset, if_pos member, loaded]
  simpa [getElem!_pos, fit] using Option.some.inj decoded

end Libp2p.SeenFind.X86_64
