import X86.Semantics
import Reference.OnTopicParams

namespace Libp2p.OnTopicParams.X86_64

open X86


def updateBack : Val := -50#64
def firstBack : Val := -25#64
def backDelta : Val := -21#64

def sites : List (List UInt8 × Instr) :=
  [([0x48,0x83,0xff,0xff], ⟨.bin .cmp .q (.reg .rdi) (.imm sentinel), 4⟩),
   ([0x75,0x60], ⟨.jcc .ne 96, 2⟩),
   ([0x49,0x69,0xc1,0xc8,0x01,0x00,0x00], ⟨.imulr .q .rax (.reg .r9) (some 456), 7⟩),
   ([0x49,0x29,0xc0], ⟨.bin .sub .q (.reg .r8) (.reg .rax), 3⟩),
   ([0x31,0xff], ⟨.bin .xor .d (.reg .rdi) (.reg .rdi), 2⟩),
   ([0x4c,0x39,0xcf], ⟨.bin .cmp .q (.reg .rdi) (.reg .r9), 3⟩),
   ([0x74,0x14], ⟨.jcc .e 20, 2⟩),
   ([0x49,0x8b,0x00], ⟨.mov .q (.reg .rax) (.mem {base := some .r8}), 3⟩),
   ([0x48,0x85,0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x74,0x15], ⟨.jcc .e 21, 2⟩),
   ([0x49,0x81,0xc0,0xc8,0x01,0x00,0x00], ⟨.bin .add .q (.reg .r8) (.imm 456), 7⟩),
   ([0x48,0xff,0xc7], ⟨.un .inc .q (.reg .rdi), 3⟩),
   ([0xeb,0xe7], ⟨.jmp (.rel firstBack), 2⟩),
   ([0x48,0xc7,0xc7,0xff,0xff,0xff,0xff], ⟨.mov .q (.reg .rdi) (.imm sentinel), 7⟩),
   ([0xeb,0x2c], ⟨.jmp (.rel 44), 2⟩),
   ([0xb8,0x01,0x00,0x00,0x00], ⟨.mov .d (.reg .rax) (.imm 1), 5⟩),
   ([0x49,0x89,0x00], ⟨.mov .q (.mem {base := some .r8}) (.reg .rax), 3⟩),
   ([0xb8,0x02,0x00,0x00,0x00], ⟨.mov .d (.reg .rax) (.imm 2), 5⟩),
   ([0x49,0x89,0x40,0x08], ⟨.mov .q (.mem {base := some .r8, disp := 8}) (.reg .rax), 4⟩),
   ([0x49,0x83,0xc0,0x10], ⟨.bin .add .q (.reg .r8) (.imm 16), 4⟩),
   ([0x31,0xc9], ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩),
   ([0x48,0x8b,0x04,0x0e], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, index := some .rcx}), 4⟩),
   ([0x49,0x89,0x04,0x08], ⟨.mov .q (.mem {base := some .r8, index := some .rcx}) (.reg .rax), 4⟩),
   ([0x48,0x83,0xc1,0x08], ⟨.bin .add .q (.reg .rcx) (.imm 8), 4⟩),
   ([0x48,0x81,0xf9,0xb8,0x01,0x00,0x00], ⟨.bin .cmp .q (.reg .rcx) (.imm 440), 7⟩),
   ([0x75,0xeb], ⟨.jcc .ne backDelta, 2⟩),
   ([0x48,0x89,0x3a], ⟨.mov .q (.mem {base := some .rdx}) (.reg .rdi), 3⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩),
   ([0x49,0x8b,0x40,0x08], ⟨.mov .q (.reg .rax) (.mem {base := some .r8, disp := 8}), 4⟩),
   ([0x48,0x83,0xc8,0x02], ⟨.bin .or .q (.reg .rax) (.imm 2), 4⟩),
   ([0x49,0x89,0x40,0x08], ⟨.mov .q (.mem {base := some .r8, disp := 8}) (.reg .rax), 4⟩),
   ([0x49,0x83,0xc0,0x10], ⟨.bin .add .q (.reg .r8) (.imm 16), 4⟩),
   ([0xb9,0x30,0x01,0x00,0x00], ⟨.mov .d (.reg .rcx) (.imm 304), 5⟩),
   ([0xeb,0xce], ⟨.jmp (.rel updateBack), 2⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 4, 6, 13, 16, 18, 21, 23, 26, 29, 31, 38, 41, 43, 50, 52, 57, 60, 65, 69, 73, 75, 79, 83, 87, 94, 96, 99, 101, 102, 106, 110, 114, 118, 123]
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

end Libp2p.OnTopicParams.X86_64
