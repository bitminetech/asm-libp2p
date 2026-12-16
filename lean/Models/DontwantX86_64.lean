import X86.Semantics
import Reference.Dontwant

namespace Libp2p.Dontwant.X86_64

open X86


def innerBack : Val := -26#64
def outerBack : Val := -71#64

def sites : List (List UInt8 × Instr) :=
  [([0x4c,0x8b,0x8f,0x98,0x04,0x00,0x00], ⟨.mov .q (.reg .r9) (.mem {base := some .rdi, disp := 1176}), 7⟩),
   ([0x4c,0x8b,0x02], ⟨.mov .q (.reg .r8) (.mem {base := some .rdx}), 3⟩),
   ([0x4d,0x0f,0xaf,0xc1], ⟨.imulr .q .r8 (.reg .r9) none, 4⟩),
   ([0xb8,0x30,0x00,0x00,0x00], ⟨.mov .d (.reg .rax) (.imm 48), 5⟩),
   ([0x4c,0x0f,0xaf,0xc0], ⟨.imulr .q .r8 (.reg .rax) none, 4⟩),
   ([0x4c,0x03,0x87,0xc8,0x05,0x00,0x00], ⟨.bin .add .q (.reg .r8) (.mem {base := some .rdi, disp := 1480}), 7⟩),
   ([0x49,0x01,0xf8], ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩),
   ([0x4d,0x85,0xc9], ⟨.bin .test .q (.reg .r9) (.reg .r9), 3⟩),
   ([0x74,0x42], ⟨.jcc .e (66), 2⟩),
   ([0x49,0x8b,0x40,0x08], ⟨.mov .q (.reg .rax) (.mem {base := some .r8, disp := 8}), 4⟩),
   ([0x48,0x3b,0x42,0x08], ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rdx, disp := 8}), 4⟩),
   ([0x75,0x2f], ⟨.jcc .ne (47), 2⟩),
   ([0x48,0x8b,0x87,0x20,0x06,0x00,0x00], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 1568}), 7⟩),
   ([0x49,0x2b,0x00], ⟨.bin .sub .q (.reg .rax) (.mem {base := some .r8}), 3⟩),
   ([0x48,0x3b,0x87,0xa0,0x04,0x00,0x00], ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rdi, disp := 1184}), 7⟩),
   ([0x73,0x1c], ⟨.jcc .ae (28), 2⟩),
   ([0x31,0xc9], ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩),
   ([0x48,0x3b,0x4a,0x08], ⟨.bin .cmp .q (.reg .rcx) (.mem {base := some .rdx, disp := 8}), 4⟩),
   ([0x74,0x22], ⟨.jcc .e (34), 2⟩),
   ([0x0f,0xb6,0x04,0x0e], ⟨.movx .zero .d .b .rax (.mem {base := some .rsi, index := some .rcx}), 4⟩),
   ([0x45,0x0f,0xb6,0x5c,0x08,0x10], ⟨.movx .zero .d .b .r11 (.mem {base := some .r8, index := some .rcx, disp := 16}), 6⟩),
   ([0x4c,0x39,0xd8], ⟨.bin .cmp .q (.reg .rax) (.reg .r11), 3⟩),
   ([0x75,0x05], ⟨.jcc .ne (5), 2⟩),
   ([0x48,0xff,0xc1], ⟨.un .inc .q (.reg .rcx), 3⟩),
   ([0xeb,0xe6], ⟨.jmp (.rel innerBack), 2⟩),
   ([0x49,0x83,0xc0,0x30], ⟨.bin .add .q (.reg .r8) (.imm 48), 4⟩),
   ([0x49,0xff,0xc9], ⟨.un .dec .q (.reg .r9), 3⟩),
   ([0xeb,0xb9], ⟨.jmp (.rel outerBack), 2⟩),
   ([0x45,0x31,0xd2], ⟨.bin .xor .d (.reg .r10) (.reg .r10), 3⟩),
   ([0xeb,0x06], ⟨.jmp (.rel (6)), 2⟩),
   ([0x41,0xba,0x01,0x00,0x00,0x00], ⟨.mov .d (.reg .r10) (.imm 1), 6⟩),
   ([0x4c,0x89,0x12], ⟨.mov .q (.mem {base := some .rdx}) (.reg .r10), 3⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 7, 10, 14, 19, 23, 30, 33, 36, 38, 42, 46, 48, 55, 58, 65, 67, 69, 73, 75, 79, 85, 88, 90, 93, 95, 99, 102, 104, 107, 109, 115, 118, 120]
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

end Libp2p.Dontwant.X86_64
