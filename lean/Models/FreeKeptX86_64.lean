import X86.Semantics
import Reference.FreeKept
import Models.HeapFreeX86_64Contract

namespace Libp2p.FreeKept.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x48,0x83,0xec,0x18], ⟨.bin .sub .q (.reg .rsp) (.imm 24), 4⟩),
   ([0x48,0x89,0x7c,0x24,0x08], ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rdi), 5⟩),
   ([0x48,0x8b,0x97,0xc0,0x07,0x00,0x00], ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi, disp := 1984}), 7⟩),
   ([0x48,0x85,0xd2], ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩),
   ([0x74,0x1f], ⟨.jcc .e 31, 2⟩),
   ([0x48,0x8b,0x44,0x17,0xf8], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, index := some .rdx, disp := -8}), 5⟩),
   ([0x48,0x89,0x87,0xc0,0x07,0x00,0x00], ⟨.mov .q (.mem {base := some .rdi, disp := 1984}) (.reg .rax), 7⟩),
   ([0x48,0x89,0x14,0x24], ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdx), 4⟩),
   ([0x48,0x89,0xe6], ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩),
   ([0xe8,0x03,0xa5,0xfe,0xff], ⟨.call (.rel (-88829)), 5⟩),
   ([0x48,0x8b,0x7c,0x24,0x08], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 8}), 5⟩),
   ([0xeb,0xd5], ⟨.jmp (.rel (-43)), 2⟩),
   ([0xb8,0x00,0x00,0x00,0x00], ⟨.mov .d (.reg .rax) (.imm 0), 5⟩),
   ([0x48,0x83,0xc4,0x18], ⟨.bin .add .q (.reg .rsp) (.imm 24), 4⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 4, 9, 16, 19, 21, 26, 33, 37, 40, 45, 50, 52, 57, 61]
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

end Libp2p.FreeKept.X86_64
