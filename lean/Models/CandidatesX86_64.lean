import X86.Semantics
import Reference.Candidates

namespace Libp2p.Candidates.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x41,0xb8,0x00,0x00,0x00,0x00], ⟨.mov .d (.reg .r8) (.imm 0), 6⟩),
   ([0x41,0xb9,0x00,0x00,0x00,0x00], ⟨.mov .d (.reg .r9) (.imm 0), 6⟩),
   ([0x48,0x8b,0x02], ⟨.mov .q (.reg .rax) (.mem {base := some .rdx}), 3⟩),
   ([0x49,0x39,0xc0], ⟨.bin .cmp .q (.reg .r8) (.reg .rax), 3⟩),
   ([0x0f,0x83,0x67,0x01,0x00,0x00], ⟨.jcc .ae (359), 6⟩),
   ([0x44,0x8b,0x57,0x04], ⟨.mov .d (.reg .r10) (.mem {base := some .rdi, disp := 4}), 4⟩),
   ([0x49,0x83,0xfa,0x01], ⟨.bin .cmp .q (.reg .r10) (.imm 1), 4⟩),
   ([0x0f,0x85,0x42,0x01,0x00,0x00], ⟨.jcc .ne (322), 6⟩),
   ([0x4c,0x8b,0x57,0x48], ⟨.mov .q (.reg .r10) (.mem {base := some .rdi, disp := 72}), 4⟩),
   ([0x49,0xf7,0xc2,0x02,0x00,0x00,0x00], ⟨.bin .test .q (.reg .r10) (.imm 2), 7⟩),
   ([0x0f,0x84,0x31,0x01,0x00,0x00], ⟨.jcc .e (305), 6⟩),
   ([0x4c,0x8b,0x5f,0x50], ⟨.mov .q (.reg .r11) (.mem {base := some .rdi, disp := 80}), 4⟩),
   ([0x49,0x83,0xfb,0xff], ⟨.bin .cmp .q (.reg .r11) (.imm (-1)), 4⟩),
   ([0x0f,0x84,0x23,0x01,0x00,0x00], ⟨.jcc .e (291), 6⟩),
   ([0x4c,0x8b,0x5a,0x10], ⟨.mov .q (.reg .r11) (.mem {base := some .rdx, disp := 16}), 4⟩),
   ([0x49,0xf7,0xc3,0x00,0x02,0x00,0x00], ⟨.bin .test .q (.reg .r11) (.imm 512), 7⟩),
   ([0x74,0x0d], ⟨.jcc .e (13), 2⟩),
   ([0x49,0xf7,0xc2,0x01,0x00,0x00,0x00], ⟨.bin .test .q (.reg .r10) (.imm 1), 7⟩),
   ([0x0f,0x84,0x09,0x01,0x00,0x00], ⟨.jcc .e (265), 6⟩),
   ([0x4c,0x8b,0x16], ⟨.mov .q (.reg .r10) (.mem {base := some .rsi}), 3⟩),
   ([0x4c,0x8b,0x5a,0x10], ⟨.mov .q (.reg .r11) (.mem {base := some .rdx, disp := 16}), 4⟩),
   ([0x49,0x83,0xcb,0x01], ⟨.bin .or .q (.reg .r11) (.imm 1), 4⟩),
   ([0x49,0x81,0xe3,0xff,0x00,0x00,0x00], ⟨.bin .and .q (.reg .r11) (.imm 255), 7⟩),
   ([0x4c,0x89,0xd0], ⟨.mov .q (.reg .rax) (.reg .r10), 3⟩),
   ([0x4c,0x21,0xd8], ⟨.bin .and .q (.reg .rax) (.reg .r11), 3⟩),
   ([0x4c,0x39,0xd8], ⟨.bin .cmp .q (.reg .rax) (.reg .r11), 3⟩),
   ([0x0f,0x85,0xe8,0x00,0x00,0x00], ⟨.jcc .ne (232), 6⟩),
   ([0x4c,0x8b,0x5a,0x18], ⟨.mov .q (.reg .r11) (.mem {base := some .rdx, disp := 24}), 4⟩),
   ([0x4c,0x89,0xd8], ⟨.mov .q (.reg .rax) (.reg .r11), 3⟩),
   ([0x48,0x25,0xff,0x00,0x00,0x00], ⟨.bin .and .q (.reg .rax) (.imm 255), 6⟩),
   ([0x49,0x85,0xc2], ⟨.bin .test .q (.reg .r10) (.reg .rax), 3⟩),
   ([0x0f,0x85,0xd2,0x00,0x00,0x00], ⟨.jcc .ne (210), 6⟩),
   ([0x49,0xf7,0xc3,0x00,0x01,0x00,0x00], ⟨.bin .test .q (.reg .r11) (.imm 256), 7⟩),
   ([0x74,0x11], ⟨.jcc .e (17), 2⟩),
   ([0x4c,0x8b,0x56,0x10], ⟨.mov .q (.reg .r10) (.mem {base := some .rsi, disp := 16}), 4⟩),
   ([0x4c,0x8b,0x5a,0x28], ⟨.mov .q (.reg .r11) (.mem {base := some .rdx, disp := 40}), 4⟩),
   ([0x4d,0x39,0xd3], ⟨.bin .cmp .q (.reg .r11) (.reg .r10), 3⟩),
   ([0x0f,0x82,0xb8,0x00,0x00,0x00], ⟨.jcc .b (184), 6⟩),
   ([0x4c,0x8b,0x97,0xa0,0x00,0x00,0x00], ⟨.mov .q (.reg .r10) (.mem {base := some .rdi, disp := 160}), 7⟩),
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
   ([0x4c,0x8b,0x5a,0x20], ⟨.mov .q (.reg .r11) (.mem {base := some .rdx, disp := 32}), 4⟩),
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
   ([0x4d,0x39,0xda], ⟨.bin .cmp .q (.reg .r10) (.reg .r11), 3⟩),
   ([0x72,0x08], ⟨.jcc .b (8), 2⟩),
   ([0x46,0x89,0x04,0x89], ⟨.mov .d (.mem {base := some .rcx, index := some .r9, scale := .s4}) (.reg .r8), 4⟩),
   ([0x49,0x83,0xc1,0x01], ⟨.bin .add .q (.reg .r9) (.imm 1), 4⟩),
   ([0x49,0x83,0xc0,0x01], ⟨.bin .add .q (.reg .r8) (.imm 1), 4⟩),
   ([0x48,0x81,0xc7,0xb8,0x00,0x00,0x00], ⟨.bin .add .q (.reg .rdi) (.imm 184), 7⟩),
   ([0x48,0x8b,0x42,0x08], ⟨.mov .q (.reg .rax) (.mem {base := some .rdx, disp := 8}), 4⟩),
   ([0x48,0x01,0xc6], ⟨.bin .add .q (.reg .rsi) (.reg .rax), 3⟩),
   ([0xe9,0x8d,0xfe,0xff,0xff], ⟨.jmp (.rel (-371)), 5⟩),
   ([0x4c,0x89,0x0a], ⟨.mov .q (.mem {base := some .rdx}) (.reg .r9), 3⟩),
   ([0xb8,0x00,0x00,0x00,0x00], ⟨.mov .d (.reg .rax) (.imm 0), 5⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 6, 12, 15, 18, 24, 28, 32, 38, 42, 49, 55, 59, 63, 69, 73, 80, 82, 89, 95, 98, 102, 106, 113, 116, 119, 122, 128, 132, 135, 141, 144, 150, 157, 159, 163, 167, 170, 176, 183, 193, 196, 198, 208, 211, 213, 218, 221, 224, 226, 236, 239, 241, 251, 254, 256, 263, 267, 277, 280, 282, 292, 295, 297, 302, 305, 308, 310, 320, 323, 325, 335, 338, 340, 347, 350, 352, 356, 360, 364, 371, 375, 378, 383, 386, 391]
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

end Libp2p.Candidates.X86_64
