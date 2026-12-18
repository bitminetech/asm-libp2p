import X86.Semantics
import Reference.GSIDontWant

namespace Libp2p.GSIDontWant.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x48,0x83,0xec,0x48], ⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩),
   ([0x48,0x89,0x3c,0x24], ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi), 4⟩),
   ([0x48,0x89,0x74,0x24,0x08], ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rsi), 5⟩),
   ([0x48,0x8b,0x87,0x90,0x04,0x00,0x00], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 1168}), 7⟩),
   ([0x48,0x85,0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x0f,0x84,0xb9,0x00,0x00,0x00], ⟨.jcc .e 185, 6⟩),
   ([0x48,0x39,0x06], ⟨.bin .cmp .q (.mem {base := some .rsi}) (.reg .rax), 3⟩),
   ([0x0f,0x82,0xb0,0x00,0x00,0x00], ⟨.jcc .b 176, 6⟩),
   ([0x48,0x8b,0x97,0x38,0x05,0x00,0x00], ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi, disp := 1336}), 7⟩),
   ([0x48,0x8b,0x8f,0x30,0x05,0x00,0x00], ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi, disp := 1328}), 7⟩),
   ([0x4c,0x8b,0x46,0x10], ⟨.mov .q (.reg .r8) (.mem {base := some .rsi, disp := 16}), 4⟩),
   ([0x48,0x85,0xd2], ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩),
   ([0x0f,0x84,0x95,0x00,0x00,0x00], ⟨.jcc .e 149, 6⟩),
   ([0x48,0x3b,0x4e,0x08], ⟨.bin .cmp .q (.reg .rcx) (.mem {base := some .rsi, disp := 8}), 4⟩),
   ([0x74,0x7b], ⟨.jcc .e 123, 2⟩),
   ([0x4c,0x8d,0x0c,0x0f], ⟨.lea .q .r9 {base := some .rdi, index := some .rcx}, 4⟩),
   ([0x49,0x8b,0x01], ⟨.mov .q (.reg .rax) (.mem {base := some .r9}), 3⟩),
   ([0x48,0xc1,0xe8,0x20], ⟨.shift .shr .q (.reg .rax) (.imm8 32), 4⟩),
   ([0x48,0x83,0xf8,0x01], ⟨.bin .cmp .q (.reg .rax) (.imm 1), 4⟩),
   ([0x75,0x6a], ⟨.jcc .ne 106, 2⟩),
   ([0x4d,0x8b,0x51,0x48], ⟨.mov .q (.reg .r10) (.mem {base := some .r9, disp := 72}), 4⟩),
   ([0x4c,0x89,0xd0], ⟨.mov .q (.reg .rax) (.reg .r10), 3⟩),
   ([0x48,0x83,0xe0,0x0a], ⟨.bin .and .q (.reg .rax) (.imm 10), 4⟩),
   ([0x48,0x83,0xf8,0x0a], ⟨.bin .cmp .q (.reg .rax) (.imm 10), 4⟩),
   ([0x75,0x59], ⟨.jcc .ne 89, 2⟩),
   ([0x49,0x83,0x79,0x50,0xff], ⟨.bin .cmp .q (.mem {base := some .r9, disp := 80}) (.imm (-1)), 5⟩),
   ([0x74,0x52], ⟨.jcc .e 82, 2⟩),
   ([0x4e,0x8b,0x1c,0x07], ⟨.mov .q (.reg .r11) (.mem {base := some .rdi, index := some .r8}), 4⟩),
   ([0x4c,0x89,0xd8], ⟨.mov .q (.reg .rax) (.reg .r11), 3⟩),
   ([0x48,0x83,0xe0,0x03], ⟨.bin .and .q (.reg .rax) (.imm 3), 4⟩),
   ([0x48,0x83,0xf8,0x03], ⟨.bin .cmp .q (.reg .rax) (.imm 3), 4⟩),
   ([0x75,0x41], ⟨.jcc .ne 65, 2⟩),
   ([0x49,0xc1,0xea,0x02], ⟨.shift .shr .q (.reg .r10) (.imm8 2), 4⟩),
   ([0x4d,0x21,0xda], ⟨.bin .and .q (.reg .r10) (.reg .r11), 3⟩),
   ([0x4c,0x23,0x56,0x20], ⟨.bin .and .q (.reg .r10) (.mem {base := some .rsi, disp := 32}), 4⟩),
   ([0x75,0x34], ⟨.jcc .ne 52, 2⟩),
   ([0x48,0x89,0x54,0x24,0x10], ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rdx), 5⟩),
   ([0x48,0x89,0x4c,0x24,0x18], ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rcx), 5⟩),
   ([0x4c,0x89,0x44,0x24,0x20], ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .r8), 5⟩),
   ([0x48,0x83,0xc6,0x30], ⟨.bin .add .q (.reg .rsi) (.imm 48), 4⟩),
   ([0x48,0x89,0x4e,0x28], ⟨.mov .q (.mem {base := some .rsi, disp := 40}) (.reg .rcx), 4⟩),
   ([0xe8,0x86,0xdf,0xfe,0xff], ⟨.call (.rel (-73850)), 5⟩),
   ([0x48,0x8b,0x3c,0x24], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩),
   ([0x48,0x8b,0x74,0x24,0x08], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 8}), 5⟩),
   ([0x48,0x8b,0x54,0x24,0x10], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 16}), 5⟩),
   ([0x48,0x8b,0x4c,0x24,0x18], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 24}), 5⟩),
   ([0x4c,0x8b,0x44,0x24,0x20], ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 32}), 5⟩),
   ([0x4c,0x03,0x46,0x18], ⟨.bin .add .q (.reg .r8) (.mem {base := some .rsi, disp := 24}), 4⟩),
   ([0x48,0x81,0xc1,0xb8,0x00,0x00,0x00], ⟨.bin .add .q (.reg .rcx) (.imm 184), 7⟩),
   ([0x48,0x83,0xea,0x01], ⟨.bin .sub .q (.reg .rdx) (.imm 1), 4⟩),
   ([0xe9,0x62,0xff,0xff,0xff], ⟨.jmp (.rel (-158)), 5⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x48,0x83,0xc4,0x48], ⟨.bin .add .q (.reg .rsp) (.imm 72), 4⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 4, 8, 13, 20, 23, 29, 32, 38, 45, 52, 56, 59, 65, 69, 71, 75, 78, 82, 86, 88, 92, 95, 99, 103, 105, 110, 112, 116, 119, 123, 127, 129, 133, 136, 140, 142, 147, 152, 157, 161, 165, 170, 174, 179, 184, 189, 194, 198, 205, 209, 214, 216, 220]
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

end Libp2p.GSIDontWant.X86_64
