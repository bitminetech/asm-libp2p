import X86.Semantics
import Reference.GSSendPartial
import Models.HeapFreeX86_64Contract

namespace Libp2p.GSSendPartial.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x48,0x83,0xec,0x18], ⟨.bin .sub .q (.reg .rsp) (.imm 24), 4⟩),
   ([0x48,0x89,0x3c,0x24], ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi), 4⟩),
   ([0x48,0x89,0x74,0x24,0x08], ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rsi), 5⟩),
   ([0x48,0x89,0x54,0x24,0x10], ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rdx), 5⟩),
   ([0xb9,0x00,0x00,0x00,0x00], ⟨.mov .d (.reg .rcx) (.imm 0), 5⟩),
   ([0x48,0x8b,0x56,0x30], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi, disp := 48}), 4⟩),
   ([0x48,0x85,0xd2], ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩),
   ([0x74,0x1e], ⟨.jcc .e (30), 2⟩),
   ([0x48,0x8b,0x56,0x38], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi, disp := 56}), 4⟩),
   ([0x48,0x01,0xd1], ⟨.bin .add .q (.reg .rcx) (.reg .rdx), 3⟩),
   ([0x48,0x83,0xc1,0x01], ⟨.bin .add .q (.reg .rcx) (.imm 1), 4⟩),
   ([0x48,0x83,0xc1,0x01], ⟨.bin .add .q (.reg .rcx) (.imm 1), 4⟩),
   ([0x48,0xc1,0xea,0x07], ⟨.shift .shr .q (.reg .rdx) (.imm8 7), 4⟩),
   ([0x48,0x85,0xd2], ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩),
   ([0x75,0xf3], ⟨.jcc .ne (-13), 2⟩),
   ([0x48,0x83,0xc6,0x18], ⟨.bin .add .q (.reg .rsi) (.imm 24), 4⟩),
   ([0xeb,0xd9], ⟨.jmp (.rel (-39)), 2⟩),
   ([0x48,0x8b,0x74,0x24,0x08], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 8}), 5⟩),
   ([0x48,0x89,0x4e,0x10], ⟨.mov .q (.mem {base := some .rsi, disp := 16}) (.reg .rcx), 4⟩),
   ([0xba,0x0a,0x00,0x00,0x00], ⟨.mov .d (.reg .rdx) (.imm 10), 5⟩),
   ([0x48,0x89,0x56,0x18], ⟨.mov .q (.mem {base := some .rsi, disp := 24}) (.reg .rdx), 4⟩),
   ([0xe8,0x6b,0x22,0x00,0x00], ⟨.call (.rel (8811)), 5⟩),
   ([0x48,0x8b,0x74,0x24,0x08], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 8}), 5⟩),
   ([0x48,0x8b,0x56,0x08], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi, disp := 8}), 4⟩),
   ([0x48,0x85,0xd2], ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩),
   ([0x0f,0x84,0x84,0x00,0x00,0x00], ⟨.jcc .e (132), 6⟩),
   ([0x48,0x8b,0x3c,0x24], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩),
   ([0x48,0x01,0xfa], ⟨.bin .add .q (.reg .rdx) (.reg .rdi), 3⟩),
   ([0x48,0x8b,0x7c,0x24,0x10], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 16}), 5⟩),
   ([0x48,0x8b,0x4e,0x30], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 48}), 4⟩),
   ([0x48,0x85,0xc9], ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩),
   ([0x74,0x59], ⟨.jcc .e (89), 2⟩),
   ([0x88,0x0a], ⟨.mov .b (.mem {base := some .rdx}) (.reg .rcx), 2⟩),
   ([0x48,0x83,0xc2,0x01], ⟨.bin .add .q (.reg .rdx) (.imm 1), 4⟩),
   ([0x48,0x8b,0x4e,0x38], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 56}), 4⟩),
   ([0x48,0x81,0xf9,0x80,0x00,0x00,0x00], ⟨.bin .cmp .q (.reg .rcx) (.imm 128), 7⟩),
   ([0x72,0x15], ⟨.jcc .b (21), 2⟩),
   ([0x48,0x89,0xc8], ⟨.mov .q (.reg .rax) (.reg .rcx), 3⟩),
   ([0x48,0x0d,0x80,0x00,0x00,0x00], ⟨.bin .or .q (.reg .rax) (.imm 128), 6⟩),
   ([0x88,0x02], ⟨.mov .b (.mem {base := some .rdx}) (.reg .rax), 2⟩),
   ([0x48,0x83,0xc2,0x01], ⟨.bin .add .q (.reg .rdx) (.imm 1), 4⟩),
   ([0x48,0xc1,0xe9,0x07], ⟨.shift .shr .q (.reg .rcx) (.imm8 7), 4⟩),
   ([0xeb,0xe2], ⟨.jmp (.rel (-30)), 2⟩),
   ([0x88,0x0a], ⟨.mov .b (.mem {base := some .rdx}) (.reg .rcx), 2⟩),
   ([0x48,0x83,0xc2,0x01], ⟨.bin .add .q (.reg .rdx) (.imm 1), 4⟩),
   ([0x48,0x8b,0x4e,0x40], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 64}), 4⟩),
   ([0x48,0x01,0xf9], ⟨.bin .add .q (.reg .rcx) (.reg .rdi), 3⟩),
   ([0x48,0x8b,0x46,0x38], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 56}), 4⟩),
   ([0x48,0x85,0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x74,0x15], ⟨.jcc .e (21), 2⟩),
   ([0x44,0x0f,0xb6,0x01], ⟨.movx .zero .d .b .r8 (.mem {base := some .rcx}), 4⟩),
   ([0x44,0x88,0x02], ⟨.mov .b (.mem {base := some .rdx}) (.reg .r8), 3⟩),
   ([0x48,0x83,0xc1,0x01], ⟨.bin .add .q (.reg .rcx) (.imm 1), 4⟩),
   ([0x48,0x83,0xc2,0x01], ⟨.bin .add .q (.reg .rdx) (.imm 1), 4⟩),
   ([0x48,0x83,0xe8,0x01], ⟨.bin .sub .q (.reg .rax) (.imm 1), 4⟩),
   ([0xeb,0xe6], ⟨.jmp (.rel (-26)), 2⟩),
   ([0x48,0x83,0xc6,0x18], ⟨.bin .add .q (.reg .rsi) (.imm 24), 4⟩),
   ([0xeb,0x9e], ⟨.jmp (.rel (-98)), 2⟩),
   ([0x48,0x8b,0x3c,0x24], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩),
   ([0x48,0x8b,0x74,0x24,0x08], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 8}), 5⟩),
   ([0x48,0x8b,0x4e,0x28], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 40}), 4⟩),
   ([0x48,0x89,0x4e,0x08], ⟨.mov .q (.mem {base := some .rsi, disp := 8}) (.reg .rcx), 4⟩),
   ([0xe8,0xd5,0x42,0xff,0xff], ⟨.call (.rel (-48427)), 5⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x48,0x83,0xc4,0x18], ⟨.bin .add .q (.reg .rsp) (.imm 24), 4⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 4, 8, 13, 18, 23, 27, 30, 32, 36, 39, 43, 47, 51, 54, 56, 60, 62, 67, 71, 76, 80, 85, 90, 94, 97, 103, 107, 110, 115, 119, 122, 124, 126, 130, 134, 141, 143, 146, 152, 154, 158, 162, 164, 166, 170, 174, 177, 181, 184, 186, 190, 193, 197, 201, 205, 207, 211, 213, 217, 222, 226, 230, 235, 237, 241]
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

end Libp2p.GSSendPartial.X86_64
