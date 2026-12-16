import X86.Semantics
import Reference.ScoreDuplicate

namespace Libp2p.ScoreDuplicate.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x48,0x83,0xec,0x48], ⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩),
   ([0x48,0x89,0x3c,0x24], ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi), 4⟩),
   ([0x48,0x89,0x74,0x24,0x08], ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rsi), 5⟩),
   ([0x48,0x8b,0x4e,0x18], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 24}), 4⟩),
   ([0x48,0x01,0xf9], ⟨.bin .add .q (.reg .rcx) (.reg .rdi), 3⟩),
   ([0x48,0x8b,0x51,0x30], ⟨.mov .q (.reg .rdx) (.mem {base := some .rcx, disp := 48}), 4⟩),
   ([0x4c,0x8b,0x06], ⟨.mov .q (.reg .r8) (.mem {base := some .rsi}), 3⟩),
   ([0x4c,0x8b,0x49,0x40], ⟨.mov .q (.reg .r9) (.mem {base := some .rcx, disp := 64}), 4⟩),
   ([0x48,0x83,0xfa,0x00], ⟨.bin .cmp .q (.reg .rdx) (.imm 0), 4⟩),
   ([0x74,0x7b], ⟨.jcc .e 123, 2⟩),
   ([0x49,0xc1,0xe1,0x20], ⟨.shift .shl .q (.reg .r9) (.imm8 32), 4⟩),
   ([0x49,0xc1,0xe9,0x20], ⟨.shift .shr .q (.reg .r9) (.imm8 32), 4⟩),
   ([0x48,0x83,0xfa,0x02], ⟨.bin .cmp .q (.reg .rdx) (.imm 2), 4⟩),
   ([0x74,0x4e], ⟨.jcc .e 78, 2⟩),
   ([0x48,0x83,0xfa,0x01], ⟨.bin .cmp .q (.reg .rdx) (.imm 1), 4⟩),
   ([0x0f,0x85,0x93,0x00,0x00,0x00], ⟨.jcc .ne 147, 6⟩),
   ([0x49,0x69,0xc1,0xc8,0x01,0x00,0x00], ⟨.imulr .q .rax (.reg .r9) (some 456), 7⟩),
   ([0x48,0x03,0x87,0x40,0x05,0x00,0x00], ⟨.bin .add .q (.reg .rax) (.mem {base := some .rdi, disp := 1344}), 7⟩),
   ([0x48,0x01,0xf8], ⟨.bin .add .q (.reg .rax) (.reg .rdi), 3⟩),
   ([0x48,0x8b,0x80,0xa0,0x01,0x00,0x00], ⟨.mov .q (.reg .rax) (.mem {base := some .rax, disp := 416}), 7⟩),
   ([0x48,0x8b,0x56,0x20], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi, disp := 32}), 4⟩),
   ([0x48,0x2b,0x51,0x38], ⟨.bin .sub .q (.reg .rdx) (.mem {base := some .rcx, disp := 56}), 4⟩),
   ([0x48,0x39,0xd0], ⟨.bin .cmp .q (.reg .rax) (.reg .rdx), 3⟩),
   ([0x72,0x6e], ⟨.jcc .b 110, 2⟩),
   ([0x4c,0x89,0x44,0x24,0x18], ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .r8), 5⟩),
   ([0x4c,0x89,0x4c,0x24,0x20], ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .r9), 5⟩),
   ([0x48,0xc7,0x44,0x24,0x28,0x00,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 0), 9⟩),
   ([0x48,0x8d,0x74,0x24,0x18], ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩),
   ([0xe8,0x91,0xfe,0xff,0xff], ⟨.call (.rel (-367)), 5⟩),
   ([0xeb,0x4f], ⟨.jmp (.rel (79)), 2⟩),
   ([0x4c,0x89,0x44,0x24,0x18], ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .r8), 5⟩),
   ([0x4c,0x89,0x4c,0x24,0x20], ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .r9), 5⟩),
   ([0x48,0xc7,0x44,0x24,0x28,0x01,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 1), 9⟩),
   ([0x48,0x8d,0x74,0x24,0x18], ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩),
   ([0xe8,0xb2,0x3a,0x00,0x00], ⟨.call (.rel (15026)), 5⟩),
   ([0xeb,0x30], ⟨.jmp (.rel (48)), 2⟩),
   ([0x48,0x8b,0x46,0x10], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 16}), 4⟩),
   ([0x48,0x83,0xf8,0x00], ⟨.bin .cmp .q (.reg .rax) (.imm 0), 4⟩),
   ([0x75,0x26], ⟨.jcc .ne 38, 2⟩),
   ([0x48,0x8b,0x46,0x08], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 8}), 4⟩),
   ([0x48,0x83,0xf8,0x0c], ⟨.bin .cmp .q (.reg .rax) (.imm 12), 4⟩),
   ([0x73,0x1c], ⟨.jcc .ae 28, 2⟩),
   ([0x48,0xd1,0xe0], ⟨.shift .shl .q (.reg .rax) (.imm8 1), 3⟩),
   ([0x48,0x01,0xc8], ⟨.bin .add .q (.reg .rax) (.reg .rcx), 3⟩),
   ([0x66,0x44,0x89,0x40,0x48], ⟨.mov .w (.mem {base := some .rax, disp := 72}) (.reg .r8), 5⟩),
   ([0x48,0xba,0x00,0x00,0x00,0x00,0x01,0x00,0x00,0x00], ⟨.mov .q (.reg .rdx) (.imm 4294967296), 10⟩),
   ([0x49,0x01,0xd1], ⟨.bin .add .q (.reg .r9) (.reg .rdx), 3⟩),
   ([0x4c,0x89,0x49,0x40], ⟨.mov .q (.mem {base := some .rcx, disp := 64}) (.reg .r9), 4⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x48,0x83,0xc4,0x48], ⟨.bin .add .q (.reg .rsp) (.imm 72), 4⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 4, 8, 13, 17, 20, 24, 27, 31, 35, 37, 41, 45, 49, 51, 55, 61, 68, 75, 78, 85, 89, 93, 96, 98, 103, 108, 117, 122, 127, 129, 134, 139, 148, 153, 158, 160, 164, 168, 170, 174, 178, 180, 183, 186, 191, 201, 204, 208, 210, 214]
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

end Libp2p.ScoreDuplicate.X86_64
