import X86.Semantics
import Reference.OnPartialSend

namespace Libp2p.OnPartialSend.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x48,0x83,0xec,0x48], ⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩),
   ([0x48,0x89,0x3c,0x24], ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi), 4⟩),
   ([0x48,0x89,0x74,0x24,0x08], ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rsi), 5⟩),
   ([0x48,0x89,0x54,0x24,0x10], ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rdx), 5⟩),
   ([0x48,0x83,0xbf,0xc0,0x04,0x00,0x00,0x00], ⟨.bin .cmp .q (.mem {base := some .rdi, disp := 1216}) (.imm 0), 8⟩),
   ([0x0f,0x84,0xe8,0x00,0x00,0x00], ⟨.jcc .e 232, 6⟩),
   ([0x48,0x8b,0x8e,0x10,0x01,0x00,0x00], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 272}), 7⟩),
   ([0x48,0x89,0xca], ⟨.mov .q (.reg .rdx) (.reg .rcx), 3⟩),
   ([0x48,0xc1,0xe2,0x20], ⟨.shift .shl .q (.reg .rdx) (.imm8 32), 4⟩),
   ([0x48,0xc1,0xea,0x20], ⟨.shift .shr .q (.reg .rdx) (.imm8 32), 4⟩),
   ([0x48,0x3b,0x97,0x38,0x05,0x00,0x00], ⟨.bin .cmp .q (.reg .rdx) (.mem {base := some .rdi, disp := 1336}), 7⟩),
   ([0x0f,0x83,0xc9,0x00,0x00,0x00], ⟨.jcc .ae 201, 6⟩),
   ([0x48,0x69,0xc2,0xb8,0x00,0x00,0x00], ⟨.imulr .q .rax (.reg .rdx) (some 184), 7⟩),
   ([0x48,0x03,0x87,0x30,0x05,0x00,0x00], ⟨.bin .add .q (.reg .rax) (.mem {base := some .rdi, disp := 1328}), 7⟩),
   ([0x4c,0x8d,0x0c,0x07], ⟨.lea .q .r9 {base := some .rdi, index := some .rax}, 4⟩),
   ([0x48,0xc1,0xe9,0x20], ⟨.shift .shr .q (.reg .rcx) (.imm8 32), 4⟩),
   ([0x49,0xb8,0x00,0x00,0x00,0x00,0x01,0x00,0x00,0x00], ⟨.mov .q (.reg .r8) (.imm 4294967296), 10⟩),
   ([0x4c,0x01,0xc1], ⟨.bin .add .q (.reg .rcx) (.reg .r8), 3⟩),
   ([0x49,0x3b,0x09], ⟨.bin .cmp .q (.reg .rcx) (.mem {base := some .r9}), 3⟩),
   ([0x0f,0x85,0x9d,0x00,0x00,0x00], ⟨.jcc .ne 157, 6⟩),
   ([0x4d,0x8b,0x41,0x48], ⟨.mov .q (.reg .r8) (.mem {base := some .r9, disp := 72}), 4⟩),
   ([0x49,0x83,0xe0,0x40], ⟨.bin .and .q (.reg .r8) (.imm 64), 4⟩),
   ([0x0f,0x84,0x8f,0x00,0x00,0x00], ⟨.jcc .e 143, 6⟩),
   ([0x48,0x89,0x54,0x24,0x18], ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rdx), 5⟩),
   ([0x48,0x89,0x44,0x24,0x28], ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rax), 5⟩),
   ([0x48,0x83,0xbe,0x18,0x01,0x00,0x00,0x00], ⟨.bin .cmp .q (.mem {base := some .rsi, disp := 280}) (.imm 0), 8⟩),
   ([0x74,0x4e], ⟨.jcc .e 78, 2⟩),
   ([0x48,0x8d,0x54,0x24,0x20], ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩),
   ([0xe8,0x29,0xa2,0xff,0xff], ⟨.call (.rel (-24023)), 5⟩),
   ([0x48,0x8b,0x44,0x24,0x20], ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 32}), 5⟩),
   ([0x48,0x83,0xf8,0xff], ⟨.bin .cmp .q (.reg .rax) (.imm (-1)), 4⟩),
   ([0x74,0x39], ⟨.jcc .e 57, 2⟩),
   ([0x48,0x8b,0x3c,0x24], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩),
   ([0x48,0x8b,0x4c,0x24,0x18], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 24}), 5⟩),
   ([0x48,0x0f,0xaf,0x8f,0x48,0x05,0x00,0x00], ⟨.imulr .q .rcx (.mem {base := some .rdi, disp := 1352}) none, 8⟩),
   ([0x48,0x01,0xc8], ⟨.bin .add .q (.reg .rax) (.reg .rcx), 3⟩),
   ([0x48,0x6b,0xc0,0x40], ⟨.imulr .q .rax (.reg .rax) (some 64), 4⟩),
   ([0x48,0x03,0x87,0x50,0x05,0x00,0x00], ⟨.bin .add .q (.reg .rax) (.mem {base := some .rdi, disp := 1360}), 7⟩),
   ([0x48,0x01,0xf8], ⟨.bin .add .q (.reg .rax) (.reg .rdi), 3⟩),
   ([0x48,0x8b,0x00], ⟨.mov .q (.reg .rax) (.mem {base := some .rax}), 3⟩),
   ([0x48,0x83,0xe0,0x08], ⟨.bin .and .q (.reg .rax) (.imm 8), 4⟩),
   ([0x74,0x0e], ⟨.jcc .e 14, 2⟩),
   ([0x48,0x8b,0x74,0x24,0x08], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 8}), 5⟩),
   ([0x48,0x81,0xc6,0xc0,0x01,0x00,0x00], ⟨.bin .add .q (.reg .rsi) (.imm 448), 7⟩),
   ([0xeb,0x16], ⟨.jmp (.rel (22)), 2⟩),
   ([0x48,0x8b,0x74,0x24,0x08], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 8}), 5⟩),
   ([0x48,0x83,0xbe,0x20,0x01,0x00,0x00,0x00], ⟨.bin .cmp .q (.mem {base := some .rsi, disp := 288}) (.imm 0), 8⟩),
   ([0x74,0x1e], ⟨.jcc .e 30, 2⟩),
   ([0x48,0x81,0xc6,0x28,0x01,0x00,0x00], ⟨.bin .add .q (.reg .rsi) (.imm 296), 7⟩),
   ([0x48,0x8b,0x44,0x24,0x28], ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩),
   ([0x48,0x89,0x46,0x28], ⟨.mov .q (.mem {base := some .rsi, disp := 40}) (.reg .rax), 4⟩),
   ([0x48,0x8b,0x3c,0x24], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩),
   ([0x48,0x8b,0x54,0x24,0x10], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 16}), 5⟩),
   ([0xe8,0x48,0x72,0x00,0x00], ⟨.call (.rel (29256)), 5⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x48,0x83,0xc4,0x48], ⟨.bin .add .q (.reg .rsp) (.imm 72), 4⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 4, 8, 13, 18, 26, 32, 39, 42, 46, 50, 57, 63, 70, 77, 81, 85, 95, 98, 101, 107, 111, 115, 121, 126, 131, 139, 141, 146, 151, 156, 160, 162, 166, 171, 179, 182, 186, 193, 196, 199, 203, 205, 210, 217, 219, 224, 232, 234, 241, 246, 250, 254, 259, 264, 266, 270]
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

end Libp2p.OnPartialSend.X86_64
