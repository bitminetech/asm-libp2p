import X86.Semantics
import Reference.ChunkTake
import Models.HeapFreeX86_64Contract

namespace Libp2p.ChunkTake.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x48,0x83,0xec,0x08], ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩),
   ([0x48,0x8b,0x0e], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi}), 3⟩),
   ([0x48,0x01,0xf9], ⟨.bin .add .q (.reg .rcx) (.reg .rdi), 3⟩),
   ([0x4c,0x8b,0x59,0x08], ⟨.mov .q (.reg .r11) (.mem {base := some .rcx, disp := 8}), 4⟩),
   ([0x4c,0x8b,0x51,0x10], ⟨.mov .q (.reg .r10) (.mem {base := some .rcx, disp := 16}), 4⟩),
   ([0x4d,0x29,0xd3], ⟨.bin .sub .q (.reg .r11) (.reg .r10), 3⟩),
   ([0x48,0x8b,0x46,0x08], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 8}), 4⟩),
   ([0x49,0x39,0xc3], ⟨.bin .cmp .q (.reg .r11) (.reg .rax), 3⟩),
   ([0x72,0x03], ⟨.jcc .b (3), 2⟩),
   ([0x49,0x89,0xc3], ⟨.mov .q (.reg .r11) (.reg .rax), 3⟩),
   ([0x48,0x8b,0x46,0x18], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 24}), 4⟩),
   ([0x48,0x01,0xc2], ⟨.bin .add .q (.reg .rdx) (.reg .rax), 3⟩),
   ([0x4c,0x8d,0x41,0x18], ⟨.lea .q .r8 {base := some .rcx, disp := 24}, 4⟩),
   ([0x4d,0x01,0xd0], ⟨.bin .add .q (.reg .r8) (.reg .r10), 3⟩),
   ([0x4c,0x89,0xd8], ⟨.mov .q (.reg .rax) (.reg .r11), 3⟩),
   ([0x48,0x85,0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x74,0x12], ⟨.jcc .e (18), 2⟩),
   ([0x45,0x0f,0xb6,0x08], ⟨.movx .zero .d .b .r9 (.mem {base := some .r8}), 4⟩),
   ([0x44,0x88,0x0a], ⟨.mov .b (.mem {base := some .rdx}) (.reg .r9), 3⟩),
   ([0x49,0xff,0xc0], ⟨.un .inc .q (.reg .r8), 3⟩),
   ([0x48,0xff,0xc2], ⟨.un .inc .q (.reg .rdx), 3⟩),
   ([0x48,0xff,0xc8], ⟨.un .dec .q (.reg .rax), 3⟩),
   ([0xeb,0xe9], ⟨.jmp (.rel (-23)), 2⟩),
   ([0x4c,0x8b,0x46,0x10], ⟨.mov .q (.reg .r8) (.mem {base := some .rsi, disp := 16}), 4⟩),
   ([0x49,0x01,0xf8], ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩),
   ([0x4d,0x8b,0x48,0x68], ⟨.mov .q (.reg .r9) (.mem {base := some .r8, disp := 104}), 4⟩),
   ([0x4d,0x29,0xd9], ⟨.bin .sub .q (.reg .r9) (.reg .r11), 3⟩),
   ([0x4d,0x01,0xda], ⟨.bin .add .q (.reg .r10) (.reg .r11), 3⟩),
   ([0x48,0x8b,0x41,0x08], ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 8}), 4⟩),
   ([0x4c,0x89,0x5e,0x08], ⟨.mov .q (.mem {base := some .rsi, disp := 8}) (.reg .r11), 4⟩),
   ([0x4c,0x89,0x51,0x10], ⟨.mov .q (.mem {base := some .rcx, disp := 16}) (.reg .r10), 4⟩),
   ([0x4d,0x89,0x48,0x68], ⟨.mov .q (.mem {base := some .r8, disp := 104}) (.reg .r9), 4⟩),
   ([0x49,0x39,0xc2], ⟨.bin .cmp .q (.reg .r10) (.reg .rax), 3⟩),
   ([0x74,0x04], ⟨.jcc .e (4), 2⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xeb,0x16], ⟨.jmp (.rel (22)), 2⟩),
   ([0x48,0x8b,0x01], ⟨.mov .q (.reg .rax) (.mem {base := some .rcx}), 3⟩),
   ([0x49,0x89,0x40,0x58], ⟨.mov .q (.mem {base := some .r8, disp := 88}) (.reg .rax), 4⟩),
   ([0x48,0x83,0xf8,0xff], ⟨.bin .cmp .q (.reg .rax) (.imm (-1)), 4⟩),
   ([0x75,0x04], ⟨.jcc .ne (4), 2⟩),
   ([0x49,0x89,0x40,0x60], ⟨.mov .q (.mem {base := some .r8, disp := 96}) (.reg .rax), 4⟩),
   ([0xe8,0x77,0x58,0xff,0xff], ⟨.call (.rel (-42889)), 5⟩),
   ([0x48,0x83,0xc4,0x08], ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 4, 7, 10, 14, 18, 21, 25, 28, 30, 33, 37, 40, 44, 47, 50, 53, 55, 59, 62, 65, 68, 71, 73, 77, 80, 84, 87, 90, 94, 98, 102, 106, 109, 111, 113, 115, 118, 122, 126, 128, 132, 137, 141]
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

end Libp2p.ChunkTake.X86_64
