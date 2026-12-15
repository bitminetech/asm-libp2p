import X86.Semantics
import Reference.StreamRemoteFin
import Models.HeapFreeX86_64Contract

namespace Libp2p.StreamRemoteFin.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x48,0x8b,0x47,0x18], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 24}), 4⟩),
   ([0x48,0xa9,0x40,0x00,0x00,0x00], ⟨.bin .test .q (.reg .rax) (.imm 64), 6⟩),
   ([0x75,0x6c], ⟨.jcc .ne 108, 2⟩),
   ([0x48,0x83,0xc8,0x40], ⟨.bin .or .q (.reg .rax) (.imm 64), 4⟩),
   ([0x48,0xa9,0x10,0x00,0x00,0x00], ⟨.bin .test .q (.reg .rax) (.imm 16), 6⟩),
   ([0x74,0x06], ⟨.jcc .e 6, 2⟩),
   ([0x48,0x0d,0x00,0x01,0x00,0x00], ⟨.bin .or .q (.reg .rax) (.imm 256), 6⟩),
   ([0x48,0x8b,0x4f,0x20], ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi, disp := 32}), 4⟩),
   ([0x48,0x83,0xf9,0x03], ⟨.bin .cmp .q (.reg .rcx) (.imm 3), 4⟩),
   ([0x74,0x0c], ⟨.jcc .e 12, 2⟩),
   ([0x48,0x83,0xf9,0x01], ⟨.bin .cmp .q (.reg .rcx) (.imm 1), 4⟩),
   ([0x77,0x46], ⟨.jcc .a 70, 2⟩),
   ([0x48,0x83,0xc8,0x08], ⟨.bin .or .q (.reg .rax) (.imm 8), 4⟩),
   ([0xeb,0x40], ⟨.jmp (.rel 64), 2⟩),
   ([0x48,0xa9,0x80,0x00,0x00,0x00], ⟨.bin .test .q (.reg .rax) (.imm 128), 6⟩),
   ([0x74,0x38], ⟨.jcc .e 56, 2⟩),
   ([0x4c,0x8b,0x06], ⟨.mov .q (.reg .r8) (.mem {base := some .rsi, disp := 0}), 3⟩),
   ([0x4c,0x8b,0x4e,0x08], ⟨.mov .q (.reg .r9) (.mem {base := some .rsi, disp := 8}), 4⟩),
   ([0x48,0x8b,0x4e,0x10], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 16}), 4⟩),
   ([0x49,0x01,0xc9], ⟨.bin .add .q (.reg .r9) (.reg .rcx), 3⟩),
   ([0x4d,0x29,0xc8], ⟨.bin .sub .q (.reg .r8) (.reg .r9), 3⟩),
   ([0x49,0x83,0xf8,0x18], ⟨.bin .cmp .q (.reg .r8) (.imm 24), 4⟩),
   ([0x72,0x28], ⟨.jcc .b 40, 2⟩),
   ([0x49,0x01,0xf1], ⟨.bin .add .q (.reg .r9) (.reg .rsi), 3⟩),
   ([0x48,0x83,0xc1,0x18], ⟨.bin .add .q (.reg .rcx) (.imm 24), 4⟩),
   ([0x48,0x8b,0x12], ⟨.mov .q (.reg .rdx) (.mem {base := some .rdx, disp := 0}), 3⟩),
   ([0x48,0x89,0x4e,0x10], ⟨.mov .q (.mem {base := some .rsi, disp := 16}) (.reg .rcx), 4⟩),
   ([0x49,0xc7,0x01,0x18,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .r9, disp := 0}) (.imm 24), 7⟩),
   ([0x49,0xc7,0x41,0x08,0x0e,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .r9, disp := 8}) (.imm 14), 8⟩),
   ([0x49,0x89,0x51,0x10], ⟨.mov .q (.mem {base := some .r9, disp := 16}) (.reg .rdx), 4⟩),
   ([0x48,0x89,0x47,0x18], ⟨.mov .q (.mem {base := some .rdi, disp := 24}) (.reg .rax), 4⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩),
   ([0xb8,0x01,0x00,0x00,0x00], ⟨.mov .d (.reg .rax) (.imm 1), 5⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 4, 10, 12, 16, 22, 24, 30, 34, 38, 40, 44, 46, 50, 52, 58, 60, 63, 67, 71, 74, 77, 81, 83, 86, 90, 93, 97, 104, 112, 116, 120, 122, 123, 128]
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

end Libp2p.StreamRemoteFin.X86_64
