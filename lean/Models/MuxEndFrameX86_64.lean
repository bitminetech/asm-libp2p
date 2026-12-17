import X86.Semantics
import Reference.MuxEndFrame

namespace Libp2p.MuxEndFrame.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x48,0x83,0xec,0x08], ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩),
   ([0x4c,0x8b,0x86,0xb0,0x00,0x00,0x00], ⟨.mov .q (.reg .r8) (.mem {base := some .rsi, disp := 176}), 7⟩),
   ([0x49,0x01,0xf8], ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩),
   ([0x49,0xc7,0xc1,0xff,0xff,0xff,0xff], ⟨.mov .q (.reg .r9) (.imm (-1)), 7⟩),
   ([0x4d,0x89,0x88,0xb8,0x05,0x00,0x00], ⟨.mov .q (.mem {base := some .r8, disp := 1464}) (.reg .r9), 7⟩),
   ([0x4c,0x8b,0x8e,0xb8,0x00,0x00,0x00], ⟨.mov .q (.reg .r9) (.mem {base := some .rsi, disp := 184}), 7⟩),
   ([0x49,0x83,0xf9,0x00], ⟨.bin .cmp .q (.reg .r9) (.imm 0), 4⟩),
   ([0x74,0x3b], ⟨.jcc .e (59), 2⟩),
   ([0x4d,0x8b,0x88,0xc8,0x05,0x00,0x00], ⟨.mov .q (.reg .r9) (.mem {base := some .r8, disp := 1480}), 7⟩),
   ([0x49,0xf7,0xc1,0x08,0x00,0x00,0x00], ⟨.bin .test .q (.reg .r9) (.imm 8), 7⟩),
   ([0x75,0x26], ⟨.jcc .ne (38), 2⟩),
   ([0x49,0xf7,0xc1,0x04,0x00,0x00,0x00], ⟨.bin .test .q (.reg .r9) (.imm 4), 7⟩),
   ([0x74,0x22], ⟨.jcc .e (34), 2⟩),
   ([0x4c,0x8b,0x06], ⟨.mov .q (.reg .r8) (.mem {base := some .rsi}), 3⟩),
   ([0x4c,0x01,0xc7], ⟨.bin .add .q (.reg .rdi) (.reg .r8), 3⟩),
   ([0x49,0x89,0xf0], ⟨.mov .q (.reg .r8) (.reg .rsi), 3⟩),
   ([0x49,0x81,0xc0,0xa0,0x00,0x00,0x00], ⟨.bin .add .q (.reg .r8) (.imm 160), 7⟩),
   ([0x48,0x89,0xd6], ⟨.mov .q (.reg .rsi) (.reg .rdx), 3⟩),
   ([0x4c,0x89,0xc2], ⟨.mov .q (.reg .rdx) (.reg .r8), 3⟩),
   ([0xe8,0x33,0xd2,0xfe,0xff], ⟨.call (.rel (-77261)), 5⟩),
   ([0xeb,0x05], ⟨.jmp (.rel (5)), 2⟩),
   ([0xe8,0x6c,0xed,0xff,0xff], ⟨.call (.rel (-4756)), 5⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x48,0x83,0xc4,0x08], ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 4, 11, 14, 21, 28, 35, 39, 41, 48, 55, 57, 64, 66, 69, 72, 75, 82, 85, 88, 93, 95, 100, 102, 106]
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

end Libp2p.MuxEndFrame.X86_64
