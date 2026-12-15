import X86.Semantics
import Reference.StreamFindProto

namespace Libp2p.StreamFindProto.X86_64

open X86


def innerBack : Val := -25#64
def outerBack : Val := -49#64

def sites : List (List UInt8 × Instr) :=
  [([0x4c,0x8b,0x87,0xa8,0x05,0x00,0x00], ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 1448}), 7⟩),
   ([0x49,0x01,0xf8], ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩),
   ([0x4c,0x8b,0x8f,0xb0,0x05,0x00,0x00], ⟨.mov .q (.reg .r9) (.mem {base := some .rdi, disp := 1456}), 7⟩),
   ([0x4c,0x8b,0x16], ⟨.mov .q (.reg .r10) (.mem {base := some .rsi}), 3⟩),
   ([0x48,0x8b,0x7e,0x08], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsi, disp := 8}), 4⟩),
   ([0x49,0x29,0xfa], ⟨.bin .sub .q (.reg .r10) (.reg .rdi), 3⟩),
   ([0x49,0xff,0xca], ⟨.un .dec .q (.reg .r10), 3⟩),
   ([0x48,0x8d,0x74,0x3e,0x10], ⟨.lea .q .rsi {base := some .rsi, index := some .rdi, disp := 16}, 5⟩),
   ([0x31,0xff], ⟨.bin .xor .d (.reg .rdi) (.reg .rdi), 2⟩),
   ([0x4c,0x39,0xcf], ⟨.bin .cmp .q (.reg .rdi) (.reg .r9), 3⟩),
   ([0x74,0x2c], ⟨.jcc .e 44, 2⟩),
   ([0x4d,0x39,0x10], ⟨.bin .cmp .q (.mem {base := some .r8}) (.reg .r10), 3⟩),
   ([0x75,0x1b], ⟨.jcc .ne 27, 2⟩),
   ([0x31,0xc9], ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩),
   ([0x4c,0x39,0xd1], ⟨.bin .cmp .q (.reg .rcx) (.reg .r10), 3⟩),
   ([0x74,0x27], ⟨.jcc .e 39, 2⟩),
   ([0x0f,0xb6,0x04,0x0e], ⟨.movx .zero .d .b .rax (.mem {base := some .rsi, index := some .rcx}), 4⟩),
   ([0x45,0x0f,0xb6,0x5c,0x08,0x08], ⟨.movx .zero .d .b .r11 (.mem {base := some .r8, index := some .rcx, disp := 8}), 6⟩),
   ([0x4c,0x39,0xd8], ⟨.bin .cmp .q (.reg .rax) (.reg .r11), 3⟩),
   ([0x75,0x05], ⟨.jcc .ne 5, 2⟩),
   ([0x48,0xff,0xc1], ⟨.un .inc .q (.reg .rcx), 3⟩),
   ([0xeb,0xe7], ⟨.jmp (.rel innerBack), 2⟩),
   ([0x49,0x81,0xc0,0x88,0x00,0x00,0x00], ⟨.bin .add .q (.reg .r8) (.imm 136), 7⟩),
   ([0x48,0xff,0xc7], ⟨.un .inc .q (.reg .rdi), 3⟩),
   ([0xeb,0xcf], ⟨.jmp (.rel outerBack), 2⟩),
   ([0x48,0xc7,0xc7,0xff,0xff,0xff,0xff], ⟨.mov .q (.reg .rdi) (.imm sentinel), 7⟩),
   ([0x48,0x89,0x3a], ⟨.mov .q (.mem {base := some .rdx}) (.reg .rdi), 3⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 7, 10, 17, 20, 24, 27, 30, 35, 37, 40, 42, 45, 47, 49, 52, 54, 58, 64, 67, 69, 72, 74, 81, 84, 86, 93, 96, 98]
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

end Libp2p.StreamFindProto.X86_64
