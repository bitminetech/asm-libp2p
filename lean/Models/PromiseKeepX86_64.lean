import X86.Semantics
import Reference.PromiseKeep

namespace Libp2p.PromiseKeep.X86_64

open X86


def backDelta : Val := -83#64
def byteDelta : Val := -29#64

def sites : List (List UInt8 × Instr) :=
  [([0xb9,0x00,0x04,0x00,0x00], ⟨.mov .d (.reg .rcx) (.imm 1024), 5⟩),
   ([0x49,0xc7,0xc0,0xff,0xff,0xff,0xff], ⟨.mov .q (.reg .r8) (.imm (-1)), 7⟩),
   ([0x48,0x8b,0x17], ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi}), 3⟩),
   ([0x48,0x83,0xf9,0x00], ⟨.bin .cmp .q (.reg .rcx) (.imm 0), 4⟩),
   ([0x74,0x4d], ⟨.jcc .e 77, 2⟩),
   ([0x48,0x8b,0x06], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩),
   ([0x4c,0x39,0xc0], ⟨.bin .cmp .q (.reg .rax) (.reg .r8), 3⟩),
   ([0x74,0x3b], ⟨.jcc .e 59, 2⟩),
   ([0x48,0x8b,0x46,0x10], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 16}), 4⟩),
   ([0x48,0x39,0xd0], ⟨.bin .cmp .q (.reg .rax) (.reg .rdx), 3⟩),
   ([0x75,0x32], ⟨.jcc .ne 50, 2⟩),
   ([0x41,0xb9,0x00,0x00,0x00,0x00], ⟨.mov .d (.reg .r9) (.imm 0), 6⟩),
   ([0x41,0xba,0x00,0x00,0x00,0x00], ⟨.mov .d (.reg .r10) (.imm 0), 6⟩),
   ([0x49,0x39,0xd1], ⟨.bin .cmp .q (.reg .r9) (.reg .rdx), 3⟩),
   ([0x74,0x18], ⟨.jcc .e 24, 2⟩),
   ([0x42,0x0f,0xb6,0x44,0x0f,0x08], ⟨.movx .zero .d .b .rax (.mem {base := some .rdi, index := some .r9, disp := 8}), 6⟩),
   ([0x46,0x0f,0xb6,0x5c,0x0e,0x18], ⟨.movx .zero .d .b .r11 (.mem {base := some .rsi, index := some .r9, disp := 24}), 6⟩),
   ([0x4c,0x31,0xd8], ⟨.bin .xor .q (.reg .rax) (.reg .r11), 3⟩),
   ([0x49,0x09,0xc2], ⟨.bin .or .q (.reg .r10) (.reg .rax), 3⟩),
   ([0x49,0x83,0xc1,0x01], ⟨.bin .add .q (.reg .r9) (.imm 1), 4⟩),
   ([0xeb,0xe3], ⟨.jmp (.rel byteDelta), 2⟩),
   ([0x49,0x83,0xfa,0x00], ⟨.bin .cmp .q (.reg .r10) (.imm 0), 4⟩),
   ([0x75,0x03], ⟨.jcc .ne 3, 2⟩),
   ([0x4c,0x89,0x06], ⟨.mov .q (.mem {base := some .rsi}) (.reg .r8), 3⟩),
   ([0x48,0x83,0xc6,0x38], ⟨.bin .add .q (.reg .rsi) (.imm 56), 4⟩),
   ([0x48,0x83,0xe9,0x01], ⟨.bin .sub .q (.reg .rcx) (.imm 1), 4⟩),
   ([0xeb,0xad], ⟨.jmp (.rel backDelta), 2⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 5, 12, 15, 19, 21, 24, 27, 29, 33, 36, 38, 44, 50, 53, 55, 61, 67, 70, 73, 77, 79, 83, 85, 88, 92, 96, 98, 100]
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

end Libp2p.PromiseKeep.X86_64
