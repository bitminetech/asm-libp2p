import X86.Semantics
import Reference.SortScore

namespace Libp2p.SortScore.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x48,0x8b,0x36], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi}), 3⟩),
   ([0xb9,0x01,0x00,0x00,0x00], ⟨.mov .d (.reg .rcx) (.imm 1), 5⟩),
   ([0x48,0x39,0xf1], ⟨.bin .cmp .q (.reg .rcx) (.reg .rsi), 3⟩),
   ([0x0f,0x83,0x01,0x01,0x00,0x00], ⟨.jcc .ae (257), 6⟩),
   ([0x44,0x8b,0x0c,0x8f], ⟨.mov .d (.reg .r9) (.mem {base := some .rdi, index := some .rcx, scale := .s4}), 4⟩),
   ([0x4d,0x69,0xd1,0xb8,0x00,0x00,0x00], ⟨.imulr .q .r10 (.reg .r9) (some 184), 7⟩),
   ([0x49,0x01,0xd2], ⟨.bin .add .q (.reg .r10) (.reg .rdx), 3⟩),
   ([0x4d,0x8b,0x92,0xa0,0x00,0x00,0x00], ⟨.mov .q (.reg .r10) (.mem {base := some .r10, disp := 160}), 7⟩),
   ([0x48,0xb8,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x80], ⟨.mov .q (.reg .rax) (.imm (-9223372036854775808)), 10⟩),
   ([0x49,0x39,0xc2], ⟨.bin .cmp .q (.reg .r10) (.reg .rax), 3⟩),
   ([0x72,0x1c], ⟨.jcc .b (28), 2⟩),
   ([0x48,0xb8,0x00,0x00,0x00,0x00,0x00,0x00,0xf0,0xff], ⟨.mov .q (.reg .rax) (.imm (-4503599627370496)), 10⟩),
   ([0x4c,0x39,0xd0], ⟨.bin .cmp .q (.reg .rax) (.reg .r10), 3⟩),
   ([0x72,0x2b], ⟨.jcc .b (43), 2⟩),
   ([0xb8,0x00,0x00,0x00,0x00], ⟨.mov .d (.reg .rax) (.imm 0), 5⟩),
   ([0x4c,0x29,0xd0], ⟨.bin .sub .q (.reg .rax) (.reg .r10), 3⟩),
   ([0x49,0x89,0xc2], ⟨.mov .q (.reg .r10) (.reg .rax), 3⟩),
   ([0xeb,0x25], ⟨.jmp (.rel (37)), 2⟩),
   ([0x48,0xb8,0x00,0x00,0x00,0x00,0x00,0x00,0xf0,0x7f], ⟨.mov .q (.reg .rax) (.imm 9218868437227405312), 10⟩),
   ([0x4c,0x39,0xd0], ⟨.bin .cmp .q (.reg .rax) (.reg .r10), 3⟩),
   ([0x72,0x0f], ⟨.jcc .b (15), 2⟩),
   ([0x48,0xb8,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x80], ⟨.mov .q (.reg .rax) (.imm (-9223372036854775808)), 10⟩),
   ([0x49,0x01,0xc2], ⟨.bin .add .q (.reg .r10) (.reg .rax), 3⟩),
   ([0xeb,0x07], ⟨.jmp (.rel (7)), 2⟩),
   ([0x49,0xc7,0xc2,0xff,0xff,0xff,0xff], ⟨.mov .q (.reg .r10) (.imm (-1)), 7⟩),
   ([0x49,0x89,0xc8], ⟨.mov .q (.reg .r8) (.reg .rcx), 3⟩),
   ([0x49,0x83,0xf8,0x00], ⟨.bin .cmp .q (.reg .r8) (.imm 0), 4⟩),
   ([0x0f,0x84,0x82,0x00,0x00,0x00], ⟨.jcc .e (130), 6⟩),
   ([0x49,0x8d,0x40,0xff], ⟨.lea .q .rax {base := some .r8, disp := -1}, 4⟩),
   ([0x44,0x8b,0x1c,0x87], ⟨.mov .d (.reg .r11) (.mem {base := some .rdi, index := some .rax, scale := .s4}), 4⟩),
   ([0x4d,0x69,0xdb,0xb8,0x00,0x00,0x00], ⟨.imulr .q .r11 (.reg .r11) (some 184), 7⟩),
   ([0x49,0x01,0xd3], ⟨.bin .add .q (.reg .r11) (.reg .rdx), 3⟩),
   ([0x4d,0x8b,0x9b,0xa0,0x00,0x00,0x00], ⟨.mov .q (.reg .r11) (.mem {base := some .r11, disp := 160}), 7⟩),
   ([0x48,0xb8,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x80], ⟨.mov .q (.reg .rax) (.imm (-9223372036854775808)), 10⟩),
   ([0x49,0x39,0xc3], ⟨.bin .cmp .q (.reg .r11) (.reg .rax), 3⟩),
   ([0x72,0x1c], ⟨.jcc .b (28), 2⟩),
   ([0x48,0xb8,0x00,0x00,0x00,0x00,0x00,0x00,0xf0,0xff], ⟨.mov .q (.reg .rax) (.imm (-4503599627370496)), 10⟩),
   ([0x4c,0x39,0xd8], ⟨.bin .cmp .q (.reg .rax) (.reg .r11), 3⟩),
   ([0x72,0x2b], ⟨.jcc .b (43), 2⟩),
   ([0xb8,0x00,0x00,0x00,0x00], ⟨.mov .d (.reg .rax) (.imm 0), 5⟩),
   ([0x4c,0x29,0xd8], ⟨.bin .sub .q (.reg .rax) (.reg .r11), 3⟩),
   ([0x49,0x89,0xc3], ⟨.mov .q (.reg .r11) (.reg .rax), 3⟩),
   ([0xeb,0x25], ⟨.jmp (.rel (37)), 2⟩),
   ([0x48,0xb8,0x00,0x00,0x00,0x00,0x00,0x00,0xf0,0x7f], ⟨.mov .q (.reg .rax) (.imm 9218868437227405312), 10⟩),
   ([0x4c,0x39,0xd8], ⟨.bin .cmp .q (.reg .rax) (.reg .r11), 3⟩),
   ([0x72,0x0f], ⟨.jcc .b (15), 2⟩),
   ([0x48,0xb8,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x80], ⟨.mov .q (.reg .rax) (.imm (-9223372036854775808)), 10⟩),
   ([0x49,0x01,0xc3], ⟨.bin .add .q (.reg .r11) (.reg .rax), 3⟩),
   ([0xeb,0x07], ⟨.jmp (.rel (7)), 2⟩),
   ([0x49,0xc7,0xc3,0x00,0x00,0x00,0x00], ⟨.mov .q (.reg .r11) (.imm 0), 7⟩),
   ([0x4d,0x39,0xd3], ⟨.bin .cmp .q (.reg .r11) (.reg .r10), 3⟩),
   ([0x73,0x14], ⟨.jcc .ae (20), 2⟩),
   ([0x49,0x8d,0x40,0xff], ⟨.lea .q .rax {base := some .r8, disp := -1}, 4⟩),
   ([0x44,0x8b,0x1c,0x87], ⟨.mov .d (.reg .r11) (.mem {base := some .rdi, index := some .rax, scale := .s4}), 4⟩),
   ([0x46,0x89,0x1c,0x87], ⟨.mov .d (.mem {base := some .rdi, index := some .r8, scale := .s4}) (.reg .r11), 4⟩),
   ([0x49,0x89,0xc0], ⟨.mov .q (.reg .r8) (.reg .rax), 3⟩),
   ([0xe9,0x74,0xff,0xff,0xff], ⟨.jmp (.rel (-140)), 5⟩),
   ([0x46,0x89,0x0c,0x87], ⟨.mov .d (.mem {base := some .rdi, index := some .r8, scale := .s4}) (.reg .r9), 4⟩),
   ([0x48,0x83,0xc1,0x01], ⟨.bin .add .q (.reg .rcx) (.imm 1), 4⟩),
   ([0xe9,0xf6,0xfe,0xff,0xff], ⟨.jmp (.rel (-266)), 5⟩),
   ([0xb8,0x00,0x00,0x00,0x00], ⟨.mov .d (.reg .rax) (.imm 0), 5⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 3, 8, 11, 17, 21, 28, 31, 38, 48, 51, 53, 63, 66, 68, 73, 76, 79, 81, 91, 94, 96, 106, 109, 111, 118, 121, 125, 131, 135, 139, 146, 149, 156, 166, 169, 171, 181, 184, 186, 191, 194, 197, 199, 209, 212, 214, 224, 227, 229, 236, 239, 241, 245, 249, 253, 256, 261, 265, 269, 274, 279]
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

end Libp2p.SortScore.X86_64
