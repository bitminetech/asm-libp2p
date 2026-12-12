import X86.Semantics
import Reference.McSent

namespace Libp2p.McSent.X86_64

open X86


def slot : Operand := .mem {base := some .rdi, index := some .rdx, scale := .s8, disp := 80}

def sites : List (List UInt8 × Instr) :=
  [([0x48,0x8b,0x0e], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi}), 3⟩),
   ([0x4c,0x8b,0x56,0x08], ⟨.mov .q (.reg .r10) (.mem {base := some .rsi, disp := 8}), 4⟩),
   ([0x48,0x89,0xd6], ⟨.mov .q (.reg .rsi) (.reg .rdx), 3⟩),
   ([0x48,0x89,0xca], ⟨.mov .q (.reg .rdx) (.reg .rcx), 3⟩),
   ([0x48,0xc1,0xea,0x05], ⟨.shift .shr .q (.reg .rdx) (.imm8 5), 4⟩),
   ([0x48,0x83,0xe1,0x1f], ⟨.bin .and .q (.reg .rcx) (.imm 31), 4⟩),
   ([0x48,0xd1,0xe1], ⟨.shift .shl .q (.reg .rcx) (.imm8 1), 3⟩),
   ([0x4c,0x8b,0x44,0xd7,0x50], ⟨.mov .q (.reg .r8) slot, 5⟩),
   ([0x4d,0x89,0xc1], ⟨.mov .q (.reg .r9) (.reg .r8), 3⟩),
   ([0x49,0xd3,0xe9], ⟨.shift .shr .q (.reg .r9) .cl, 3⟩),
   ([0x49,0x83,0xe1,0x03], ⟨.bin .and .q (.reg .r9) (.imm 3), 4⟩),
   ([0x41,0xbb,0x03,0x00,0x00,0x00], ⟨.mov .d (.reg .r11) (.imm 3), 6⟩),
   ([0x4d,0x39,0xda], ⟨.bin .cmp .q (.reg .r10) (.reg .r11), 3⟩),
   ([0x4d,0x0f,0x43,0xd3], ⟨.cmov .ae .q .r10 (.reg .r11), 4⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x4d,0x39,0xd1], ⟨.bin .cmp .q (.reg .r9) (.reg .r10), 3⟩),
   ([0x73,0x15], ⟨.jcc .ae 21, 2⟩),
   ([0xb8,0x01,0x00,0x00,0x00], ⟨.mov .d (.reg .rax) (.imm 1), 5⟩),
   ([0x48,0xd3,0xe0], ⟨.shift .shl .q (.reg .rax) .cl, 3⟩),
   ([0x49,0x01,0xc0], ⟨.bin .add .q (.reg .r8) (.reg .rax), 3⟩),
   ([0x4c,0x89,0x44,0xd7,0x50], ⟨.mov .q slot (.reg .r8), 5⟩),
   ([0xb8,0x01,0x00,0x00,0x00], ⟨.mov .d (.reg .rax) (.imm 1), 5⟩),
   ([0x48,0x89,0x06], ⟨.mov .q (.mem {base := some .rsi}) (.reg .rax), 3⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat :=
  [0,3,7,10,13,17,21,24,29,32,35,39,45,48,52,54,57,59,64,67,70,75,80,83,85]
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

end Libp2p.McSent.X86_64
