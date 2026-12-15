import X86.Semantics
import Reference.IdxDel

namespace Libp2p.IdxDel.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x4c,0x8b,0x06], ⟨.mov .q (.reg .r8) (.mem {base := some .rsi}), 3⟩),
   ([0x4c,0x8b,0x4e,0x08], ⟨.mov .q (.reg .r9) (.mem {base := some .rsi, disp := 0x8}), 4⟩),
   ([0x4c,0x0f,0xaf,0x4e,0x10], ⟨.imulr .q .r9 (.mem {base := some .rsi, disp := 0x10}) none, 5⟩),
   ([0x49,0x01,0xd1], ⟨.bin .add .q (.reg .r9) (.reg .rdx), 3⟩),
   ([0x4d,0x8b,0x11], ⟨.mov .q (.reg .r10) (.mem {base := some .r9}), 3⟩),
   ([0x49,0x83,0xc1,0x08], ⟨.bin .add .q (.reg .r9) (.imm 0x8), 4⟩),
   ([0x48,0xb8,0x25,0x23,0x22,0x84,0xe4,0x9c,0xf2,0xcb], ⟨.mov .q (.reg .rax) (.imm 0xcbf29ce484222325), 10⟩),
   ([0x4d,0x85,0xd2], ⟨.bin .test .q (.reg .r10) (.reg .r10), 3⟩),
   ([0x74,0x1d], ⟨.jcc .e (29#64), 2⟩),
   ([0x45,0x0f,0xb6,0x19], ⟨.movx .zero .d .b .r11 (.mem {base := some .r9}), 4⟩),
   ([0x4c,0x31,0xd8], ⟨.bin .xor .q (.reg .rax) (.reg .r11), 3⟩),
   ([0x49,0xbb,0xb3,0x01,0x00,0x00,0x00,0x01,0x00,0x00], ⟨.mov .q (.reg .r11) (.imm 0x100000001b3), 10⟩),
   ([0x49,0x0f,0xaf,0xc3], ⟨.imulr .q .rax (.reg .r11) none, 4⟩),
   ([0x49,0xff,0xc1], ⟨.un .inc .q (.reg .r9), 3⟩),
   ([0x49,0xff,0xca], ⟨.un .dec .q (.reg .r10), 3⟩),
   ([0xeb,0xde], ⟨.jmp (.rel (-34#64)), 2⟩),
   ([0x45,0x31,0xc9], ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩),
   ([0x41,0xba,0x40,0x00,0x00,0x00], ⟨.mov .d (.reg .r10) (.imm 0x40), 6⟩),
   ([0x49,0x89,0xc3], ⟨.mov .q (.reg .r11) (.reg .rax), 3⟩),
   ([0x49,0xc1,0xeb,0x3f], ⟨.shift .shr .q (.reg .r11) (.imm8 63), 4⟩),
   ([0x48,0x01,0xc0], ⟨.bin .add .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x4f,0x8d,0x0c,0x4b], ⟨.lea .q .r9 {base := some .r11, index := some .r9, scale := .s2}, 4⟩),
   ([0x4d,0x89,0xcb], ⟨.mov .q (.reg .r11) (.reg .r9), 3⟩),
   ([0x4c,0x2b,0x1e], ⟨.bin .sub .q (.reg .r11) (.mem {base := some .rsi}), 3⟩),
   ([0x4d,0x0f,0x43,0xcb], ⟨.cmov .ae .q .r9 (.reg .r11), 4⟩),
   ([0x49,0xff,0xca], ⟨.un .dec .q (.reg .r10), 3⟩),
   ([0x75,0xe3], ⟨.jcc .ne (-29#64), 2⟩),
   ([0x4c,0x3b,0x06], ⟨.bin .cmp .q (.reg .r8) (.mem {base := some .rsi}), 3⟩),
   ([0x75,0x29], ⟨.jcc .ne (41#64), 2⟩),
   ([0x4c,0x89,0xc9], ⟨.mov .q (.reg .rcx) (.reg .r9), 3⟩),
   ([0x44,0x8b,0x0c,0x8f], ⟨.mov .d (.reg .r9) (.mem {base := some .rdi, index := some .rcx, scale := .s4}), 4⟩),
   ([0x4d,0x85,0xc9], ⟨.bin .test .q (.reg .r9) (.reg .r9), 3⟩),
   ([0x74,0x44], ⟨.jcc .e (68#64), 2⟩),
   ([0x49,0xff,0xc9], ⟨.un .dec .q (.reg .r9), 3⟩),
   ([0x4c,0x3b,0x06], ⟨.bin .cmp .q (.reg .r8) (.mem {base := some .rsi}), 3⟩),
   ([0x75,0x86], ⟨.jcc .ne (-122#64), 2⟩),
   ([0x4c,0x3b,0x4e,0x08], ⟨.bin .cmp .q (.reg .r9) (.mem {base := some .rsi, disp := 0x8}), 4⟩),
   ([0x75,0x03], ⟨.jcc .ne (3#64), 2⟩),
   ([0x49,0x89,0xc8], ⟨.mov .q (.reg .r8) (.reg .rcx), 3⟩),
   ([0x48,0xff,0xc1], ⟨.un .inc .q (.reg .rcx), 3⟩),
   ([0x48,0x3b,0x0e], ⟨.bin .cmp .q (.reg .rcx) (.mem {base := some .rsi}), 3⟩),
   ([0x72,0xde], ⟨.jcc .b (-34#64), 2⟩),
   ([0x31,0xc9], ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩),
   ([0xeb,0xda], ⟨.jmp (.rel (-38#64)), 2⟩),
   ([0x49,0x39,0xc8], ⟨.bin .cmp .q (.reg .r8) (.reg .rcx), 3⟩),
   ([0x77,0x0c], ⟨.jcc .a (12#64), 2⟩),
   ([0x4d,0x39,0xc1], ⟨.bin .cmp .q (.reg .r9) (.reg .r8), 3⟩),
   ([0x76,0x11], ⟨.jcc .be (17#64), 2⟩),
   ([0x49,0x39,0xc9], ⟨.bin .cmp .q (.reg .r9) (.reg .rcx), 3⟩),
   ([0x77,0x0c], ⟨.jcc .a (12#64), 2⟩),
   ([0xeb,0xe3], ⟨.jmp (.rel (-29#64)), 2⟩),
   ([0x4d,0x39,0xc1], ⟨.bin .cmp .q (.reg .r9) (.reg .r8), 3⟩),
   ([0x77,0xde], ⟨.jcc .a (-34#64), 2⟩),
   ([0x49,0x39,0xc9], ⟨.bin .cmp .q (.reg .r9) (.reg .rcx), 3⟩),
   ([0x76,0xd9], ⟨.jcc .be (-39#64), 2⟩),
   ([0x8b,0x04,0x8f], ⟨.mov .d (.reg .rax) (.mem {base := some .rdi, index := some .rcx, scale := .s4}), 3⟩),
   ([0x42,0x89,0x04,0x87], ⟨.mov .d (.mem {base := some .rdi, index := some .r8, scale := .s4}) (.reg .rax), 4⟩),
   ([0x49,0x89,0xc8], ⟨.mov .q (.reg .r8) (.reg .rcx), 3⟩),
   ([0xeb,0xcd], ⟨.jmp (.rel (-51#64)), 2⟩),
   ([0x4c,0x3b,0x06], ⟨.bin .cmp .q (.reg .r8) (.mem {base := some .rsi}), 3⟩),
   ([0x74,0x08], ⟨.jcc .e (8#64), 2⟩),
   ([0x42,0xc7,0x04,0x87,0x00,0x00,0x00,0x00], ⟨.mov .d (.mem {base := some .rdi, index := some .r8, scale := .s4}) (.imm 0x0), 8⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 3, 7, 12, 15, 18, 22, 32, 35, 37, 41, 44, 54, 58, 61, 64, 66, 69, 75, 78, 82, 85, 89, 92, 95, 99, 102, 104, 107, 109, 112, 116, 119, 121, 124, 127, 129, 133, 135, 138, 141, 144, 146, 148, 150, 153, 155, 158, 160, 163, 165, 167, 170, 172, 175, 177, 180, 184, 187, 189, 192, 194, 202, 204]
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

end Libp2p.IdxDel.X86_64
