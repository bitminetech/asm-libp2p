import X86.Semantics
import Reference.IdxFind

namespace Libp2p.IdxFind.X86_64

open X86


def innerBack : Val := -27#64
def outerBack : Val := -86#64

def sites : List (List UInt8 × Instr) :=
  [([0x4c,0x8b,0x4e,0x20], ⟨.mov .q (.reg .r9) (.mem {base := some .rsi, disp := 32}), 4⟩),
   ([0x4c,0x8b,0x06], ⟨.mov .q (.reg .r8) (.mem {base := some .rsi}), 3⟩),
   ([0x49,0x01,0xf8], ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩),
   ([0x47,0x8b,0x14,0x88], ⟨.mov .d (.reg .r10) (.mem {base := some .r8, index := some .r9, scale := .s4}), 4⟩),
   ([0x4d,0x85,0xd2], ⟨.bin .test .q (.reg .r10) (.reg .r10), 3⟩),
   ([0x74,0x47], ⟨.jcc .e 71, 2⟩),
   ([0x49,0xff,0xca], ⟨.un .dec .q (.reg .r10), 3⟩),
   ([0x4c,0x8b,0x46,0x18], ⟨.mov .q (.reg .r8) (.mem {base := some .rsi, disp := 24}), 4⟩),
   ([0x4d,0x0f,0xaf,0xc2], ⟨.imulr .q .r8 (.reg .r10) none, 4⟩),
   ([0x4c,0x03,0x46,0x10], ⟨.bin .add .q (.reg .r8) (.mem {base := some .rsi, disp := 16}), 4⟩),
   ([0x49,0x01,0xf8], ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩),
   ([0x49,0x8b,0x00], ⟨.mov .q (.reg .rax) (.mem {base := some .r8}), 3⟩),
   ([0x48,0x3b,0x46,0x28], ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rsi, disp := 40}), 4⟩),
   ([0x75,0x1d], ⟨.jcc .ne 29, 2⟩),
   ([0x31,0xc9], ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩),
   ([0x48,0x3b,0x4e,0x28], ⟨.bin .cmp .q (.reg .rcx) (.mem {base := some .rsi, disp := 40}), 4⟩),
   ([0x74,0x2b], ⟨.jcc .e 43, 2⟩),
   ([0x0f,0xb6,0x44,0x0e,0x30], ⟨.movx .zero .d .b .rax (.mem {base := some .rsi, index := some .rcx, disp := 48}), 5⟩),
   ([0x45,0x0f,0xb6,0x5c,0x08,0x08], ⟨.movx .zero .d .b .r11 (.mem {base := some .r8, index := some .rcx, disp := 8}), 6⟩),
   ([0x4c,0x39,0xd8], ⟨.bin .cmp .q (.reg .rax) (.reg .r11), 3⟩),
   ([0x75,0x05], ⟨.jcc .ne 5, 2⟩),
   ([0x48,0xff,0xc1], ⟨.un .inc .q (.reg .rcx), 3⟩),
   ([0xeb,0xe5], ⟨.jmp (.rel innerBack), 2⟩),
   ([0x49,0xff,0xc1], ⟨.un .inc .q (.reg .r9), 3⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x4c,0x3b,0x4e,0x08], ⟨.bin .cmp .q (.reg .r9) (.mem {base := some .rsi, disp := 8}), 4⟩),
   ([0x4c,0x0f,0x44,0xc8], ⟨.cmov .e .q .r9 (.reg .rax), 4⟩),
   ([0xeb,0xaa], ⟨.jmp (.rel outerBack), 2⟩),
   ([0x49,0xc7,0xc2,0xff,0xff,0xff,0xff], ⟨.mov .q (.reg .r10) (.imm sentinel), 7⟩),
   ([0x4c,0x89,0x12], ⟨.mov .q (.mem {base := some .rdx}) (.reg .r10), 3⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 4, 7, 10, 14, 17, 19, 22, 26, 30, 34, 37, 40, 44, 46, 48, 52, 54, 59, 65, 68, 70, 73, 75, 78, 80, 84, 88, 90, 97, 100, 102]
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

end Libp2p.IdxFind.X86_64
