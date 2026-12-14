import X86.Semantics
import Reference.ConnPending

namespace Libp2p.ConnPending.X86_64

open X86


def backDelta : Val := -96#64

def sites : List (List UInt8 × Instr) :=
  [([0x4c,0x8b,0x87,0x20,0x05,0x00,0x00], ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 1312}), 7⟩),
   ([0x48,0x8b,0x8e,0xf0,0x05,0x00,0x00], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 1520}), 7⟩),
   ([0x41,0xb9,0x01,0x00,0x00,0x00], ⟨.mov .d (.reg .r9) (.imm 1), 6⟩),
   ([0x4c,0x8b,0x96,0xd8,0x05,0x00,0x00], ⟨.mov .q (.reg .r10) (.mem {base := some .rsi, disp := 1496}), 7⟩),
   ([0x49,0x83,0xfa,0x00], ⟨.bin .cmp .q (.reg .r10) (.imm 0), 4⟩),
   ([0x75,0x73], ⟨.jcc .ne 115, 2⟩),
   ([0x4c,0x8b,0x96,0x60,0x06,0x00,0x00], ⟨.mov .q (.reg .r10) (.mem {base := some .rsi, disp := 1632}), 7⟩),
   ([0x49,0x83,0xfa,0x00], ⟨.bin .cmp .q (.reg .r10) (.imm 0), 4⟩),
   ([0x75,0x66], ⟨.jcc .ne 102, 2⟩),
   ([0x48,0x83,0xf9,0xff], ⟨.bin .cmp .q (.reg .rcx) (.imm sentinel), 4⟩),
   ([0x74,0x5a], ⟨.jcc .e 90, 2⟩),
   ([0x48,0x69,0xc1,0x70,0x01,0x00,0x00], ⟨.imulr .q .rax (.reg .rcx) (some 368), 7⟩),
   ([0x4c,0x01,0xc0], ⟨.bin .add .q (.reg .rax) (.reg .r8), 3⟩),
   ([0x4c,0x8b,0x54,0x07,0x18], ⟨.mov .q (.reg .r10) (.mem {base := some .rdi, index := some .rax, disp := 24}), 5⟩),
   ([0x4d,0x89,0xd3], ⟨.mov .q (.reg .r11) (.reg .r10), 3⟩),
   ([0x49,0x81,0xe3,0x26,0x01,0x00,0x00], ⟨.bin .and .q (.reg .r11) (.imm 294), 7⟩),
   ([0x75,0x45], ⟨.jcc .ne 69, 2⟩),
   ([0x49,0x83,0xe2,0x18], ⟨.bin .and .q (.reg .r10) (.imm 24), 4⟩),
   ([0x49,0x83,0xfa,0x08], ⟨.bin .cmp .q (.reg .r10) (.imm 8), 4⟩),
   ([0x74,0x3b], ⟨.jcc .e 59, 2⟩),
   ([0x4c,0x8b,0x54,0x07,0x50], ⟨.mov .q (.reg .r10) (.mem {base := some .rdi, index := some .rax, disp := 80}), 5⟩),
   ([0x49,0x81,0xe2,0x00,0x00,0xff,0xff], ⟨.bin .and .q (.reg .r10) (.imm 0xffffffffffff0000), 7⟩),
   ([0x75,0x2d], ⟨.jcc .ne 45, 2⟩),
   ([0x4c,0x8b,0x54,0x07,0x58], ⟨.mov .q (.reg .r10) (.mem {base := some .rdi, index := some .rax, disp := 88}), 5⟩),
   ([0x49,0x83,0xfa,0xff], ⟨.bin .cmp .q (.reg .r10) (.imm sentinel), 4⟩),
   ([0x74,0x15], ⟨.jcc .e 21, 2⟩),
   ([0x4c,0x8b,0x56,0x08], ⟨.mov .q (.reg .r10) (.mem {base := some .rsi, disp := 8}), 4⟩),
   ([0x49,0x83,0xe2,0x02], ⟨.bin .and .q (.reg .r10) (.imm 2), 4⟩),
   ([0x74,0x18], ⟨.jcc .e 24, 2⟩),
   ([0x4c,0x8b,0x54,0x07,0x40], ⟨.mov .q (.reg .r10) (.mem {base := some .rdi, index := some .rax, disp := 64}), 5⟩),
   ([0x49,0x83,0xfa,0x00], ⟨.bin .cmp .q (.reg .r10) (.imm 0), 4⟩),
   ([0x75,0x0d], ⟨.jcc .ne 13, 2⟩),
   ([0x48,0x8b,0x4c,0x07,0x70], ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi, index := some .rax, disp := 112}), 5⟩),
   ([0xeb,0xa0], ⟨.jmp (.rel backDelta), 2⟩),
   ([0x41,0xb9,0x00,0x00,0x00,0x00], ⟨.mov .d (.reg .r9) (.imm 0), 6⟩),
   ([0x4c,0x89,0x0a], ⟨.mov .q (.mem {base := some .rdx}) (.reg .r9), 3⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 7, 14, 20, 27, 31, 33, 40, 44, 46, 50, 52, 59, 62, 67, 70, 77, 79, 83, 87, 89, 94, 101, 103, 108, 112, 114, 118, 122, 124, 129, 133, 135, 140, 142, 148, 151, 153]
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

end Libp2p.ConnPending.X86_64
