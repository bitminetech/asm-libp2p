import X86.Semantics
import Reference.AllocSlot

namespace Libp2p.AllocSlot.X86_64

open X86


def backDelta : Val := -35#64
def clearDelta : Val := -23#64

def sites : List (List UInt8 × Instr) :=
  [([0x48,0x8b,0x0f], ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi}), 3⟩),
   ([0x4c,0x8b,0x47,0x08], ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 8}), 4⟩),
   ([0x4c,0x8b,0x4f,0x10], ⟨.mov .q (.reg .r9) (.mem {base := some .rdi, disp := 16}), 4⟩),
   ([0x49,0x83,0xf8,0x00], ⟨.bin .cmp .q (.reg .r8) (.imm 0), 4⟩),
   ([0x74,0x48], ⟨.jcc .e 72, 2⟩),
   ([0x4c,0x8d,0x14,0x0e], ⟨.lea .q .r10 {base := some .rsi, index := some .rcx}, 4⟩),
   ([0x49,0x8b,0x02], ⟨.mov .q (.reg .rax) (.mem {base := some .r10}), 3⟩),
   ([0x49,0x89,0xc3], ⟨.mov .q (.reg .r11) (.reg .rax), 3⟩),
   ([0x49,0xc1,0xeb,0x20], ⟨.shift .shr .q (.reg .r11) (.imm8 32), 4⟩),
   ([0x49,0x83,0xfb,0x00], ⟨.bin .cmp .q (.reg .r11) (.imm 0), 4⟩),
   ([0x74,0x09], ⟨.jcc .e 9, 2⟩),
   ([0x4c,0x01,0xc9], ⟨.bin .add .q (.reg .rcx) (.reg .r9), 3⟩),
   ([0x49,0x83,0xe8,0x01], ⟨.bin .sub .q (.reg .r8) (.imm 1), 4⟩),
   ([0xeb,0xdd], ⟨.jmp (.rel backDelta), 2⟩),
   ([0x48,0x83,0xc0,0x01], ⟨.bin .add .q (.reg .rax) (.imm 1), 4⟩),
   ([0x49,0xbb,0x00,0x00,0x00,0x00,0x01,0x00,0x00,0x00], ⟨.mov .q (.reg .r11) (.imm 4294967296), 10⟩),
   ([0x4c,0x09,0xd8], ⟨.bin .or .q (.reg .rax) (.reg .r11), 3⟩),
   ([0x49,0x89,0x02], ⟨.mov .q (.mem {base := some .r10}) (.reg .rax), 3⟩),
   ([0x49,0x83,0xc2,0x08], ⟨.bin .add .q (.reg .r10) (.imm 8), 4⟩),
   ([0x49,0x83,0xe9,0x08], ⟨.bin .sub .q (.reg .r9) (.imm 8), 4⟩),
   ([0x49,0x83,0xf9,0x00], ⟨.bin .cmp .q (.reg .r9) (.imm 0), 4⟩),
   ([0x74,0x0e], ⟨.jcc .e 14, 2⟩),
   ([0x49,0xc7,0x02,0x00,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .r10}) (.imm 0), 7⟩),
   ([0xeb,0xe9], ⟨.jmp (.rel clearDelta), 2⟩),
   ([0xb9,0x00,0x00,0x00,0x00], ⟨.mov .d (.reg .rcx) (.imm 0), 5⟩),
   ([0x48,0x89,0x0a], ⟨.mov .q (.mem {base := some .rdx}) (.reg .rcx), 3⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 3, 7, 11, 15, 17, 21, 24, 27, 31, 35, 37, 40, 44, 46, 50, 60, 63, 66, 70, 74, 78, 80, 87, 89, 94, 97, 99]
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

end Libp2p.AllocSlot.X86_64
