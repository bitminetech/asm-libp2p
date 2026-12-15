import X86.Semantics
import Reference.TopicFind

namespace Libp2p.TopicFind.X86_64

open X86


def innerBack : Val := -26#64
def outerBack : Val := -62#64

def sites : List (List UInt8 × Instr) :=
  [([0x4c,0x8b,0x87,0x40,0x05,0x00,0x00], ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 1344}), 7⟩),
   ([0x49,0x01,0xf8], ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩),
   ([0x4c,0x8b,0x8f,0x48,0x05,0x00,0x00], ⟨.mov .q (.reg .r9) (.mem {base := some .rdi, disp := 1352}), 7⟩),
   ([0x4c,0x8b,0x16], ⟨.mov .q (.reg .r10) (.mem {base := some .rsi}), 3⟩),
   ([0x49,0x83,0xc2,0x08], ⟨.bin .add .q (.reg .r10) (.imm 8), 4⟩),
   ([0x31,0xff], ⟨.bin .xor .d (.reg .rdi) (.reg .rdi), 2⟩),
   ([0x4c,0x39,0xcf], ⟨.bin .cmp .q (.reg .rdi) (.reg .r9), 3⟩),
   ([0x74,0x39], ⟨.jcc .e 57, 2⟩),
   ([0x49,0x8b,0x40,0x10], ⟨.mov .q (.reg .rax) (.mem {base := some .r8, disp := 16}), 4⟩),
   ([0x48,0x83,0xc0,0x08], ⟨.bin .add .q (.reg .rax) (.imm 8), 4⟩),
   ([0x49,0x0f,0xaf,0x00], ⟨.imulr .q .rax (.mem {base := some .r8}) none, 4⟩),
   ([0x4c,0x39,0xd0], ⟨.bin .cmp .q (.reg .rax) (.reg .r10), 3⟩),
   ([0x75,0x1c], ⟨.jcc .ne 28, 2⟩),
   ([0x31,0xc9], ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩),
   ([0x4c,0x39,0xd1], ⟨.bin .cmp .q (.reg .rcx) (.reg .r10), 3⟩),
   ([0x74,0x28], ⟨.jcc .e 40, 2⟩),
   ([0x0f,0xb6,0x44,0x0e,0x08], ⟨.movx .zero .d .b .rax (.mem {base := some .rsi, index := some .rcx, disp := 8}), 5⟩),
   ([0x45,0x0f,0xb6,0x5c,0x08,0x18], ⟨.movx .zero .d .b .r11 (.mem {base := some .r8, index := some .rcx, disp := 24}), 6⟩),
   ([0x4c,0x39,0xd8], ⟨.bin .cmp .q (.reg .rax) (.reg .r11), 3⟩),
   ([0x75,0x05], ⟨.jcc .ne 5, 2⟩),
   ([0x48,0xff,0xc1], ⟨.un .inc .q (.reg .rcx), 3⟩),
   ([0xeb,0xe6], ⟨.jmp (.rel innerBack), 2⟩),
   ([0x49,0x81,0xc0,0xc8,0x01,0x00,0x00], ⟨.bin .add .q (.reg .r8) (.imm 456), 7⟩),
   ([0x48,0xff,0xc7], ⟨.un .inc .q (.reg .rdi), 3⟩),
   ([0xeb,0xc2], ⟨.jmp (.rel outerBack), 2⟩),
   ([0x48,0xc7,0xc7,0xff,0xff,0xff,0xff], ⟨.mov .q (.reg .rdi) (.imm sentinel), 7⟩),
   ([0x48,0x89,0x3a], ⟨.mov .q (.mem {base := some .rdx}) (.reg .rdi), 3⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 7, 10, 17, 20, 24, 26, 29, 31, 35, 39, 43, 46, 48, 50, 53, 55, 60, 66, 69, 71, 74, 76, 83, 86, 88, 95, 98, 100]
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

end Libp2p.TopicFind.X86_64
