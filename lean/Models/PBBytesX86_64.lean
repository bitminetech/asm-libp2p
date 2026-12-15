import X86.Semantics
import Reference.PBBytes
import Models.HeapFreeX86_64Contract

namespace Libp2p.PBBytes.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x48,0x03,0x77,0x10], ⟨.bin .add .q (.reg .rsi) (.mem {base := some .rdi, disp := 16}), 4⟩),
   ([0x48,0x03,0x57,0x18], ⟨.bin .add .q (.reg .rdx) (.mem {base := some .rdi, disp := 24}), 4⟩),
   ([0x49,0x89,0xd0], ⟨.mov .q (.reg .r8) (.reg .rdx), 3⟩),
   ([0x48,0x8b,0x07], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi}), 3⟩),
   ([0x48,0xc1,0xe0,0x03], ⟨.shift .shl .q (.reg .rax) (.imm8 3), 4⟩),
   ([0x48,0x83,0xc0,0x02], ⟨.bin .add .q (.reg .rax) (.imm 2), 4⟩),
   ([0x48,0x3d,0x80,0x00,0x00,0x00], ⟨.bin .cmp .q (.reg .rax) (.imm 128), 6⟩),
   ([0x72,0x16], ⟨.jcc .b 22, 2⟩),
   ([0x49,0x89,0xc1], ⟨.mov .q (.reg .r9) (.reg .rax), 3⟩),
   ([0x49,0x81,0xc9,0x80,0x00,0x00,0x00], ⟨.bin .or .q (.reg .r9) (.imm 128), 7⟩),
   ([0x45,0x88,0x08], ⟨.mov .b (.mem {base := some .r8}) (.reg .r9), 3⟩),
   ([0x49,0xff,0xc0], ⟨.un .inc .q (.reg .r8), 3⟩),
   ([0x48,0xc1,0xe8,0x07], ⟨.shift .shr .q (.reg .rax) (.imm8 7), 4⟩),
   ([0xeb,0xe2], ⟨.jmp (.rel (-30)), 2⟩),
   ([0x41,0x88,0x00], ⟨.mov .b (.mem {base := some .r8}) (.reg .rax), 3⟩),
   ([0x49,0xff,0xc0], ⟨.un .inc .q (.reg .r8), 3⟩),
   ([0x48,0x8b,0x47,0x08], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 8}), 4⟩),
   ([0x48,0x3d,0x80,0x00,0x00,0x00], ⟨.bin .cmp .q (.reg .rax) (.imm 128), 6⟩),
   ([0x72,0x16], ⟨.jcc .b 22, 2⟩),
   ([0x49,0x89,0xc1], ⟨.mov .q (.reg .r9) (.reg .rax), 3⟩),
   ([0x49,0x81,0xc9,0x80,0x00,0x00,0x00], ⟨.bin .or .q (.reg .r9) (.imm 128), 7⟩),
   ([0x45,0x88,0x08], ⟨.mov .b (.mem {base := some .r8}) (.reg .r9), 3⟩),
   ([0x49,0xff,0xc0], ⟨.un .inc .q (.reg .r8), 3⟩),
   ([0x48,0xc1,0xe8,0x07], ⟨.shift .shr .q (.reg .rax) (.imm8 7), 4⟩),
   ([0xeb,0xe2], ⟨.jmp (.rel (-30)), 2⟩),
   ([0x41,0x88,0x00], ⟨.mov .b (.mem {base := some .r8}) (.reg .rax), 3⟩),
   ([0x49,0xff,0xc0], ⟨.un .inc .q (.reg .r8), 3⟩),
   ([0x48,0x8b,0x47,0x08], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 8}), 4⟩),
   ([0x48,0x85,0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x74,0x12], ⟨.jcc .e 18, 2⟩),
   ([0x44,0x0f,0xb6,0x0e], ⟨.movx .zero .d .b .r9 (.mem {base := some .rsi}), 4⟩),
   ([0x45,0x88,0x08], ⟨.mov .b (.mem {base := some .r8}) (.reg .r9), 3⟩),
   ([0x48,0xff,0xc6], ⟨.un .inc .q (.reg .rsi), 3⟩),
   ([0x49,0xff,0xc0], ⟨.un .inc .q (.reg .r8), 3⟩),
   ([0x48,0xff,0xc8], ⟨.un .dec .q (.reg .rax), 3⟩),
   ([0xeb,0xe9], ⟨.jmp (.rel (-23)), 2⟩),
   ([0x49,0x29,0xd0], ⟨.bin .sub .q (.reg .r8) (.reg .rdx), 3⟩),
   ([0x4c,0x89,0x01], ⟨.mov .q (.mem {base := some .rcx}) (.reg .r8), 3⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 4, 8, 11, 14, 18, 22, 28, 30, 33, 40, 43, 46, 50, 52, 55, 58, 62, 68, 70, 73, 80, 83, 86, 90, 92, 95, 98, 102, 105, 107, 111, 114, 117, 120, 123, 125, 128, 131, 133]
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

end Libp2p.PBBytes.X86_64
