import X86.Semantics
import Reference.StreamKill

namespace Libp2p.StreamKill.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x48,0x83,0xec,0x08], ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩),
   ([0x48,0x8b,0x0e], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi}), 3⟩),
   ([0x48,0x01,0xf9], ⟨.bin .add .q (.reg .rcx) (.reg .rdi), 3⟩),
   ([0x48,0x8b,0x41,0x18], ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 24}), 4⟩),
   ([0x4c,0x8b,0x59,0x20], ⟨.mov .q (.reg .r11) (.mem {base := some .rcx, disp := 32}), 4⟩),
   ([0x4c,0x8b,0x02], ⟨.mov .q (.reg .r8) (.mem {base := some .rdx}), 3⟩),
   ([0x4c,0x8b,0x4a,0x08], ⟨.mov .q (.reg .r9) (.mem {base := some .rdx, disp := 8}), 4⟩),
   ([0x4c,0x8b,0x52,0x10], ⟨.mov .q (.reg .r10) (.mem {base := some .rdx, disp := 16}), 4⟩),
   ([0x4d,0x01,0xd1], ⟨.bin .add .q (.reg .r9) (.reg .r10), 3⟩),
   ([0x4d,0x29,0xc8], ⟨.bin .sub .q (.reg .r8) (.reg .r9), 3⟩),
   ([0x49,0x01,0xd1], ⟨.bin .add .q (.reg .r9) (.reg .rdx), 3⟩),
   ([0x49,0x83,0xfb,0x03], ⟨.bin .cmp .q (.reg .r11) (.imm 3), 4⟩),
   ([0x75,0x2c], ⟨.jcc .ne 44, 2⟩),
   ([0x48,0xa9,0x80,0x00,0x00,0x00], ⟨.bin .test .q (.reg .rax) (.imm 128), 6⟩),
   ([0x74,0x70], ⟨.jcc .e 112, 2⟩),
   ([0x48,0x83,0xe0,0x50], ⟨.bin .and .q (.reg .rax) (.imm 80), 4⟩),
   ([0x48,0x83,0xf8,0x50], ⟨.bin .cmp .q (.reg .rax) (.imm 80), 4⟩),
   ([0x74,0x66], ⟨.jcc .e 102, 2⟩),
   ([0x49,0x83,0xf8,0x18], ⟨.bin .cmp .q (.reg .r8) (.imm 24), 4⟩),
   ([0x72,0x60], ⟨.jcc .b 96, 2⟩),
   ([0x48,0x8b,0x8e,0xa0,0x00,0x00,0x00], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 160}), 7⟩),
   ([0xb8,0x18,0x00,0x00,0x00], ⟨.mov .d (.reg .rax) (.imm 24), 5⟩),
   ([0x41,0xbb,0x0f,0x00,0x00,0x00], ⟨.mov .d (.reg .r11) (.imm 15), 6⟩),
   ([0xeb,0x3a], ⟨.jmp (.rel (58)), 2⟩),
   ([0x4d,0x85,0xdb], ⟨.bin .test .q (.reg .r11) (.reg .r11), 3⟩),
   ([0x75,0x47], ⟨.jcc .ne 71, 2⟩),
   ([0x48,0xa9,0x01,0x00,0x00,0x00], ⟨.bin .test .q (.reg .rax) (.imm 1), 6⟩),
   ([0x74,0x3f], ⟨.jcc .e 63, 2⟩),
   ([0x4c,0x8b,0x99,0x60,0x01,0x00,0x00], ⟨.mov .q (.reg .r11) (.mem {base := some .rcx, disp := 352}), 7⟩),
   ([0x49,0x83,0xfb,0x03], ⟨.bin .cmp .q (.reg .r11) (.imm 3), 4⟩),
   ([0x75,0x32], ⟨.jcc .ne 50, 2⟩),
   ([0x49,0x83,0xf8,0x20], ⟨.bin .cmp .q (.reg .r8) (.imm 32), 4⟩),
   ([0x72,0x2c], ⟨.jcc .b 44, 2⟩),
   ([0x48,0x8b,0x86,0xa8,0x00,0x00,0x00], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 168}), 7⟩),
   ([0x48,0x8b,0x49,0x30], ⟨.mov .q (.reg .rcx) (.mem {base := some .rcx, disp := 48}), 4⟩),
   ([0x49,0x89,0x41,0x18], ⟨.mov .q (.mem {base := some .r9, disp := 24}) (.reg .rax), 4⟩),
   ([0xb8,0x20,0x00,0x00,0x00], ⟨.mov .d (.reg .rax) (.imm 32), 5⟩),
   ([0x41,0xbb,0x0c,0x00,0x00,0x00], ⟨.mov .d (.reg .r11) (.imm 12), 6⟩),
   ([0x49,0x01,0xc2], ⟨.bin .add .q (.reg .r10) (.reg .rax), 3⟩),
   ([0x4c,0x89,0x52,0x10], ⟨.mov .q (.mem {base := some .rdx, disp := 16}) (.reg .r10), 4⟩),
   ([0x49,0x89,0x01], ⟨.mov .q (.mem {base := some .r9}) (.reg .rax), 3⟩),
   ([0x4d,0x89,0x59,0x08], ⟨.mov .q (.mem {base := some .r9, disp := 8}) (.reg .r11), 4⟩),
   ([0x49,0x89,0x49,0x10], ⟨.mov .q (.mem {base := some .r9, disp := 16}) (.reg .rcx), 4⟩),
   ([0xe8,0x37,0xfe,0xff,0xff], ⟨.call (.rel (-457)), 5⟩),
   ([0x48,0x83,0xc4,0x08], ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 4, 7, 10, 14, 18, 21, 25, 29, 32, 35, 38, 42, 44, 50, 52, 56, 60, 62, 66, 68, 75, 80, 86, 88, 91, 93, 99, 101, 108, 112, 114, 118, 120, 127, 131, 135, 140, 146, 149, 153, 156, 160, 164, 169, 173]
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

end Libp2p.StreamKill.X86_64
