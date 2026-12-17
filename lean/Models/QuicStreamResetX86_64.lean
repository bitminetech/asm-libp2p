import X86.Semantics
import Reference.QuicStreamReset

namespace Libp2p.QuicStreamReset.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x48,0x83,0xec,0x08], ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩),
   ([0x4c,0x8b,0x87,0x28,0x05,0x00,0x00], ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 1320}), 7⟩),
   ([0x4c,0x8b,0x8e,0xb8,0x00,0x00,0x00], ⟨.mov .q (.reg .r9) (.mem {base := some .rsi, disp := 184}), 7⟩),
   ([0x4d,0x39,0xc1], ⟨.bin .cmp .q (.reg .r9) (.reg .r8), 3⟩),
   ([0x73,0x77], ⟨.jcc .ae (119), 2⟩),
   ([0x4c,0x8b,0x8e,0xc0,0x00,0x00,0x00], ⟨.mov .q (.reg .r9) (.mem {base := some .rsi, disp := 192}), 7⟩),
   ([0x4d,0x39,0xc1], ⟨.bin .cmp .q (.reg .r9) (.reg .r8), 3⟩),
   ([0x73,0x6b], ⟨.jcc .ae (107), 2⟩),
   ([0x4c,0x8b,0x8e,0xc8,0x00,0x00,0x00], ⟨.mov .q (.reg .r9) (.mem {base := some .rsi, disp := 200}), 7⟩),
   ([0x4d,0x85,0xc9], ⟨.bin .test .q (.reg .r9) (.reg .r9), 3⟩),
   ([0x74,0x5f], ⟨.jcc .e (95), 2⟩),
   ([0x4c,0x8b,0x8e,0xd0,0x00,0x00,0x00], ⟨.mov .q (.reg .r9) (.mem {base := some .rsi, disp := 208}), 7⟩),
   ([0x4c,0x8b,0x96,0xb0,0x00,0x00,0x00], ⟨.mov .q (.reg .r10) (.mem {base := some .rsi, disp := 176}), 7⟩),
   ([0x4d,0x39,0xd1], ⟨.bin .cmp .q (.reg .r9) (.reg .r10), 3⟩),
   ([0x75,0x4c], ⟨.jcc .ne (76), 2⟩),
   ([0x4c,0x8b,0x8f,0xe0,0x05,0x00,0x00], ⟨.mov .q (.reg .r9) (.mem {base := some .rdi, disp := 1504}), 7⟩),
   ([0x49,0x01,0xf9], ⟨.bin .add .q (.reg .r9) (.reg .rdi), 3⟩),
   ([0x4d,0x8b,0x19], ⟨.mov .q (.reg .r11) (.mem {base := some .r9}), 3⟩),
   ([0x49,0x8b,0x49,0x10], ⟨.mov .q (.reg .rcx) (.mem {base := some .r9, disp := 16}), 4⟩),
   ([0x49,0x29,0xcb], ⟨.bin .sub .q (.reg .r11) (.reg .rcx), 3⟩),
   ([0x49,0x83,0xfb,0x38], ⟨.bin .cmp .q (.reg .r11) (.imm 56), 4⟩),
   ([0x72,0x2d], ⟨.jcc .b (45), 2⟩),
   ([0x4d,0x89,0xc8], ⟨.mov .q (.reg .r8) (.reg .r9), 3⟩),
   ([0x49,0x01,0xc8], ⟨.bin .add .q (.reg .r8) (.reg .rcx), 3⟩),
   ([0x49,0x83,0xc0,0x18], ⟨.bin .add .q (.reg .r8) (.imm 24), 4⟩),
   ([0x48,0x83,0xc1,0x20], ⟨.bin .add .q (.reg .rcx) (.imm 32), 4⟩),
   ([0x49,0x89,0x49,0x10], ⟨.mov .q (.mem {base := some .r9, disp := 16}) (.reg .rcx), 4⟩),
   ([0xb8,0x20,0x00,0x00,0x00], ⟨.mov .d (.reg .rax) (.imm 32), 5⟩),
   ([0x49,0x89,0x00], ⟨.mov .q (.mem {base := some .r8}) (.reg .rax), 3⟩),
   ([0xb8,0x06,0x00,0x00,0x00], ⟨.mov .d (.reg .rax) (.imm 6), 5⟩),
   ([0x49,0x89,0x40,0x08], ⟨.mov .q (.mem {base := some .r8, disp := 8}) (.reg .rax), 4⟩),
   ([0x4d,0x89,0x50,0x10], ⟨.mov .q (.mem {base := some .r8, disp := 16}) (.reg .r10), 4⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x49,0x89,0x40,0x18], ⟨.mov .q (.mem {base := some .r8, disp := 24}) (.reg .rax), 4⟩),
   ([0xe8,0x02,0xeb,0xff,0xff], ⟨.call (.rel (-5374)), 5⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x48,0x83,0xc4,0x08], ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 4, 11, 18, 21, 23, 30, 33, 35, 42, 45, 47, 54, 61, 64, 66, 73, 76, 79, 83, 86, 90, 92, 95, 98, 102, 106, 110, 115, 118, 123, 127, 131, 133, 137, 142, 144, 148]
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

end Libp2p.QuicStreamReset.X86_64
