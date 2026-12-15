import X86.Semantics
import Reference.ConnProposeMuxer
import Models.HeapFreeX86_64Contract

namespace Libp2p.ConnProposeMuxer.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x4c,0x8b,0x87,0x98,0x00,0x00,0x00], ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 152}), 7⟩),
   ([0x49,0x81,0xf8,0xde,0x02,0x00,0x00], ⟨.bin .cmp .q (.reg .r8) (.imm 734), 7⟩),
   ([0x77,0x57], ⟨.jcc .a 87, 2⟩),
   ([0x48,0x8b,0x47,0x08], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 8}), 4⟩),
   ([0x48,0x83,0xc8,0x10], ⟨.bin .or .q (.reg .rax) (.imm 16), 4⟩),
   ([0x48,0x8b,0x0a], ⟨.mov .q (.reg .rcx) (.mem {base := some .rdx}), 3⟩),
   ([0xf7,0xc1,0x01,0x00,0x00,0x00], ⟨.bin .test .d (.reg .rcx) (.imm 1), 6⟩),
   ([0x75,0x06], ⟨.jcc .ne 6, 2⟩),
   ([0x48,0x0d,0x80,0x00,0x00,0x00], ⟨.bin .or .q (.reg .rax) (.imm 128), 6⟩),
   ([0x48,0xa9,0x80,0x00,0x00,0x00], ⟨.bin .test .q (.reg .rax) (.imm 128), 6⟩),
   ([0x74,0x04], ⟨.jcc .e 4, 2⟩),
   ([0x48,0x83,0xc6,0x28], ⟨.bin .add .q (.reg .rsi) (.imm 40), 4⟩),
   ([0x48,0x89,0x47,0x08], ⟨.mov .q (.mem {base := some .rdi, disp := 8}) (.reg .rax), 4⟩),
   ([0x49,0x8d,0x48,0x22], ⟨.lea .q .rcx {base := some .r8, disp := 34}, 4⟩),
   ([0x48,0x89,0x8f,0x98,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rdi, disp := 152}) (.reg .rcx), 7⟩),
   ([0x4e,0x8d,0x8c,0x07,0xa0,0x00,0x00,0x00], ⟨.lea .q .r9 {base := some .rdi, index := some .r8, disp := 160}, 8⟩),
   ([0xb9,0x22,0x00,0x00,0x00], ⟨.mov .d (.reg .rcx) (.imm 34), 5⟩),
   ([0x31,0xd2], ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩),
   ([0x48,0x39,0xca], ⟨.bin .cmp .q (.reg .rdx) (.reg .rcx), 3⟩),
   ([0x74,0x15], ⟨.jcc .e 21, 2⟩),
   ([0x4c,0x0f,0xb6,0x04,0x16], ⟨.movx .zero .q .b .r8 (.mem {base := some .rsi, index := some .rdx}), 5⟩),
   ([0x45,0x88,0x04,0x11], ⟨.mov .b (.mem {base := some .r9, index := some .rdx}) (.reg .r8), 4⟩),
   ([0x48,0x83,0xc2,0x01], ⟨.bin .add .q (.reg .rdx) (.imm 1), 4⟩),
   ([0xeb,0xec], ⟨.jmp (.rel (-20)), 2⟩),
   ([0xb8,0x01,0x00,0x00,0x00], ⟨.mov .d (.reg .rax) (.imm 1), 5⟩),
   ([0xc3], ⟨.ret, 1⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 7, 14, 16, 20, 24, 27, 33, 35, 41, 47, 49, 53, 57, 61, 68, 76, 81, 83, 86, 88, 93, 97, 101, 103, 108, 109, 111]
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

end Libp2p.ConnProposeMuxer.X86_64
