import X86.Semantics
import Reference.GossipPeerDown
import Models.HeapFreeX86_64Contract

namespace Libp2p.GossipPeerDown.X86_64

open X86

def sites : List (List UInt8 × Instr) :=
  [([0x48,0x83,0xec,0x38], ⟨.bin .sub .q (.reg .rsp) (.imm 56), 4⟩),
   ([0x48,0x8d,0x46,0x08], ⟨.lea .q .rax {base := some .rsi, disp := 8}, 4⟩),
   ([0x48,0x89,0x44,0x24,0x08], ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rax), 5⟩),
   ([0x48,0x8d,0x87,0x98,0x03,0x00,0x00], ⟨.lea .q .rax {base := some .rdi, disp := 920}, 7⟩),
   ([0x48,0x89,0x44,0x24,0x10], ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rax), 5⟩),
   ([0x48,0x8b,0x46,0x10], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 16}), 4⟩),
   ([0x48,0x89,0x44,0x24,0x18], ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rax), 5⟩),
   ([0x48,0x8b,0x46,0x18], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 24}), 4⟩),
   ([0x48,0x01,0xf8], ⟨.bin .add .q (.reg .rax) (.reg .rdi), 3⟩),
   ([0x48,0x89,0x44,0x24,0x20], ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩),
   ([0x48,0x8b,0x46,0x20], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 32}), 4⟩),
   ([0x48,0x01,0xf8], ⟨.bin .add .q (.reg .rax) (.reg .rdi), 3⟩),
   ([0x48,0x89,0x44,0x24,0x28], ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rax), 5⟩),
   ([0xe8,0xb1,0xef,0xff,0xff], ⟨.call (.rel (-4175)), 5⟩),
   ([0x48,0x8b,0x44,0x24,0x18], ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 24}), 5⟩),
   ([0x48,0x85,0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x0f,0x84,0xae,0x00,0x00,0x00], ⟨.jcc .e 174, 6⟩),
   ([0x48,0x8b,0x7c,0x24,0x20], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 32}), 5⟩),
   ([0x48,0x8b,0x74,0x24,0x28], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 40}), 5⟩),
   ([0x48,0x8b,0x06], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩),
   ([0x48,0x85,0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x74,0x74], ⟨.jcc .e 116, 2⟩),
   ([0x48,0x8b,0x07], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi}), 3⟩),
   ([0x48,0x83,0xe0,0x02], ⟨.bin .and .q (.reg .rax) (.imm 2), 4⟩),
   ([0x74,0x19], ⟨.jcc .e 25, 2⟩),
   ([0x48,0x8b,0x54,0x24,0x08], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 8}), 5⟩),
   ([0x48,0x8b,0x4c,0x24,0x10], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 16}), 5⟩),
   ([0xe8,0x49,0x22,0x00,0x00], ⟨.call (.rel 8777), 5⟩),
   ([0x48,0x8b,0x7c,0x24,0x20], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 32}), 5⟩),
   ([0x48,0x8b,0x74,0x24,0x28], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 40}), 5⟩),
   ([0x48,0x8b,0x07], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi}), 3⟩),
   ([0x48,0x89,0xc1], ⟨.mov .q (.reg .rcx) (.reg .rax), 3⟩),
   ([0x48,0x83,0xe1,0x01], ⟨.bin .and .q (.reg .rcx) (.imm 1), 4⟩),
   ([0x48,0x8b,0x96,0x38,0x01,0x00,0x00], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi, disp := 312}), 7⟩),
   ([0x48,0x29,0xca], ⟨.bin .sub .q (.reg .rdx) (.reg .rcx), 3⟩),
   ([0x48,0x89,0x96,0x38,0x01,0x00,0x00], ⟨.mov .q (.mem {base := some .rsi, disp := 312}) (.reg .rdx), 7⟩),
   ([0x48,0xc1,0xe8,0x02], ⟨.shift .shr .q (.reg .rax) (.imm8 2), 4⟩),
   ([0x48,0x83,0xe0,0x01], ⟨.bin .and .q (.reg .rax) (.imm 1), 4⟩),
   ([0x4c,0x8b,0x86,0x28,0x01,0x00,0x00], ⟨.mov .q (.reg .r8) (.mem {base := some .rsi, disp := 296}), 7⟩),
   ([0x49,0x29,0xc0], ⟨.bin .sub .q (.reg .r8) (.reg .rax), 3⟩),
   ([0x4c,0x89,0x86,0x28,0x01,0x00,0x00], ⟨.mov .q (.mem {base := some .rsi, disp := 296}) (.reg .r8), 7⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x48,0x89,0x07], ⟨.mov .q (.mem {base := some .rdi}) (.reg .rax), 3⟩),
   ([0x48,0x8b,0x4e,0x08], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 8}), 4⟩),
   ([0x4c,0x8b,0x8e,0x20,0x01,0x00,0x00], ⟨.mov .q (.reg .r9) (.mem {base := some .rsi, disp := 288}), 7⟩),
   ([0x48,0x09,0xd1], ⟨.bin .or .q (.reg .rcx) (.reg .rdx), 3⟩),
   ([0x4c,0x09,0xc9], ⟨.bin .or .q (.reg .rcx) (.reg .r9), 3⟩),
   ([0x4c,0x09,0xc1], ⟨.bin .or .q (.reg .rcx) (.reg .r8), 3⟩),
   ([0x75,0x03], ⟨.jcc .ne 3, 2⟩),
   ([0x48,0x89,0x06], ⟨.mov .q (.mem {base := some .rsi}) (.reg .rax), 3⟩),
   ([0x48,0x83,0xc7,0x40], ⟨.bin .add .q (.reg .rdi) (.imm 64), 4⟩),
   ([0x48,0x81,0xc6,0xc8,0x01,0x00,0x00], ⟨.bin .add .q (.reg .rsi) (.imm 456), 7⟩),
   ([0x48,0x89,0x7c,0x24,0x20], ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdi), 5⟩),
   ([0x48,0x89,0x74,0x24,0x28], ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rsi), 5⟩),
   ([0x48,0x8b,0x44,0x24,0x18], ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 24}), 5⟩),
   ([0x48,0x83,0xe8,0x01], ⟨.bin .sub .q (.reg .rax) (.imm 1), 4⟩),
   ([0x48,0x89,0x44,0x24,0x18], ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rax), 5⟩),
   ([0xe9,0x44,0xff,0xff,0xff], ⟨.jmp (.rel (-188)), 5⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x48,0x83,0xc4,0x38], ⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 4, 8, 13, 20, 25, 29, 34, 38, 41, 46, 50, 53, 58, 63, 68, 71, 77, 82, 87, 90, 93, 95, 98, 102, 104, 109, 114, 119, 124, 129, 132, 135, 139, 146, 149, 156, 160, 164, 171, 174, 181, 183, 186, 190, 197, 200, 203, 206, 208, 211, 215, 222, 227, 232, 237, 241, 246, 251, 253, 257]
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

end Libp2p.GossipPeerDown.X86_64
