import X86.Semantics
import Reference.GossipPeerUp

namespace Libp2p.GossipPeerUp.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x48,0x81,0xec,0x88,0x00,0x00,0x00], ⟨.bin .sub .q (.reg .rsp) (.imm 136), 7⟩),
   ([0x48,0x89,0x7c,0x24,0x20], ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdi), 5⟩),
   ([0x48,0x89,0x74,0x24,0x28], ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rsi), 5⟩),
   ([0x4c,0x8b,0x0e], ⟨.mov .q (.reg .r9) (.mem {base := some .rsi}), 3⟩),
   ([0x49,0xc7,0xc2,0xb8,0x00,0x00,0x00], ⟨.mov .q (.reg .r10) (.imm 184), 7⟩),
   ([0x4d,0x0f,0xaf,0xca], ⟨.imulr .q .r9 (.reg .r10) none, 4⟩),
   ([0x4c,0x8b,0x87,0x30,0x05,0x00,0x00], ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 1328}), 7⟩),
   ([0x4d,0x01,0xc8], ⟨.bin .add .q (.reg .r8) (.reg .r9), 3⟩),
   ([0x4c,0x89,0x44,0x24,0x30], ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .r8), 5⟩),
   ([0x49,0x01,0xf8], ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩),
   ([0x48,0xc7,0xc1,0x00,0x00,0x00,0x00], ⟨.mov .q (.reg .rcx) (.imm 0), 7⟩),
   ([0x49,0x89,0x88,0xa8,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .r8, disp := 168}) (.reg .rcx), 7⟩),
   ([0x49,0x89,0x88,0xb0,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .r8, disp := 176}) (.reg .rcx), 7⟩),
   ([0x48,0x8d,0x54,0x24,0x40], ⟨.lea .q .rdx {base := some .rsp, disp := 64}, 5⟩),
   ([0xe8,0x20,0xf1,0xff,0xff], ⟨.call (.rel (-3808)), 5⟩),
   ([0x48,0x8b,0x74,0x24,0x20], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 32}), 5⟩),
   ([0x4c,0x8b,0x8e,0x98,0x04,0x00,0x00], ⟨.mov .q (.reg .r9) (.mem {base := some .rsi, disp := 1176}), 7⟩),
   ([0x49,0xc7,0xc2,0x30,0x00,0x00,0x00], ⟨.mov .q (.reg .r10) (.imm 48), 7⟩),
   ([0x4d,0x0f,0xaf,0xca], ⟨.imulr .q .r9 (.reg .r10) none, 4⟩),
   ([0x4c,0x89,0x4c,0x24,0x48], ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .r9), 5⟩),
   ([0x48,0xc7,0xc1,0x00,0x00,0x00,0x00], ⟨.mov .q (.reg .rcx) (.imm 0), 7⟩),
   ([0x48,0x89,0x4c,0x24,0x50], ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .rcx), 5⟩),
   ([0x4c,0x89,0x4c,0x24,0x58], ⟨.mov .q (.mem {base := some .rsp, disp := 88}) (.reg .r9), 5⟩),
   ([0x4c,0x8b,0x44,0x24,0x40], ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 64}), 5⟩),
   ([0x4c,0x01,0xc6], ⟨.bin .add .q (.reg .rsi) (.reg .r8), 3⟩),
   ([0x48,0x8d,0x7c,0x24,0x48], ⟨.lea .q .rdi {base := some .rsp, disp := 72}, 5⟩),
   ([0xe8,0xd1,0x20,0xff,0xff], ⟨.call (.rel (-57135)), 5⟩),
   ([0x48,0x8b,0x7c,0x24,0x20], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 32}), 5⟩),
   ([0x4c,0x8b,0x44,0x24,0x30], ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 48}), 5⟩),
   ([0x49,0x01,0xf8], ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩),
   ([0x4d,0x8b,0x48,0x08], ⟨.mov .q (.reg .r9) (.mem {base := some .r8, disp := 8}), 4⟩),
   ([0x49,0xc7,0xc2,0x90,0x06,0x00,0x00], ⟨.mov .q (.reg .r10) (.imm 1680), 7⟩),
   ([0x4d,0x0f,0xaf,0xca], ⟨.imulr .q .r9 (.reg .r10) none, 4⟩),
   ([0x4c,0x8b,0x87,0x10,0x05,0x00,0x00], ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 1296}), 7⟩),
   ([0x4d,0x01,0xc8], ⟨.bin .add .q (.reg .r8) (.reg .r9), 3⟩),
   ([0x4c,0x89,0x44,0x24,0x40], ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .r8), 5⟩),
   ([0x48,0xc7,0xc1,0x02,0x00,0x00,0x00], ⟨.mov .q (.reg .rcx) (.imm 2), 7⟩),
   ([0x48,0x89,0x4c,0x24,0x48], ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rcx), 5⟩),
   ([0x48,0xc7,0xc1,0x00,0x00,0x00,0x00], ⟨.mov .q (.reg .rcx) (.imm 0), 7⟩),
   ([0x48,0x89,0x4c,0x24,0x50], ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .rcx), 5⟩),
   ([0x48,0x89,0x4c,0x24,0x58], ⟨.mov .q (.mem {base := some .rsp, disp := 88}) (.reg .rcx), 5⟩),
   ([0x4c,0x8b,0x87,0x88,0x04,0x00,0x00], ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 1160}), 7⟩),
   ([0x4c,0x8b,0x8f,0xb8,0x04,0x00,0x00], ⟨.mov .q (.reg .r9) (.mem {base := some .rdi, disp := 1208}), 7⟩),
   ([0x4d,0x01,0xc8], ⟨.bin .add .q (.reg .r8) (.reg .r9), 3⟩),
   ([0x48,0xc7,0xc1,0x01,0x00,0x00,0x00], ⟨.mov .q (.reg .rcx) (.imm 1), 7⟩),
   ([0x49,0x01,0xc8], ⟨.bin .add .q (.reg .r8) (.reg .rcx), 3⟩),
   ([0x4c,0x89,0x44,0x24,0x60], ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.reg .r8), 5⟩),
   ([0x48,0x8d,0x74,0x24,0x40], ⟨.lea .q .rsi {base := some .rsp, disp := 64}, 5⟩),
   ([0x48,0x8d,0x54,0x24,0x68], ⟨.lea .q .rdx {base := some .rsp, disp := 104}, 5⟩),
   ([0xe8,0x0a,0xd5,0x00,0x00], ⟨.call (.rel (54538)), 5⟩),
   ([0x48,0x8b,0x4c,0x24,0x68], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 104}), 5⟩),
   ([0x48,0x85,0xc9], ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩),
   ([0x74,0x2a], ⟨.jcc .e 42, 2⟩),
   ([0x48,0x8b,0x7c,0x24,0x20], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 32}), 5⟩),
   ([0x48,0x8d,0x74,0x24,0x68], ⟨.lea .q .rsi {base := some .rsp, disp := 104}, 5⟩),
   ([0x48,0x8d,0x54,0x24,0x70], ⟨.lea .q .rdx {base := some .rsp, disp := 112}, 5⟩),
   ([0xe8,0x0c,0xa4,0xff,0xff], ⟨.call (.rel (-23540)), 5⟩),
   ([0x48,0x8b,0x7c,0x24,0x20], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 32}), 5⟩),
   ([0x4c,0x8b,0x44,0x24,0x30], ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 48}), 5⟩),
   ([0x49,0x01,0xf8], ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩),
   ([0x48,0x8b,0x4c,0x24,0x70], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 112}), 5⟩),
   ([0x49,0x89,0x48,0x50], ⟨.mov .q (.mem {base := some .r8, disp := 80}) (.reg .rcx), 4⟩),
   ([0x48,0xc7,0xc0,0x00,0x00,0x00,0x00], ⟨.mov .q (.reg .rax) (.imm 0), 7⟩),
   ([0x48,0x81,0xc4,0x88,0x00,0x00,0x00], ⟨.bin .add .q (.reg .rsp) (.imm 136), 7⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 7, 12, 17, 20, 27, 31, 38, 41, 46, 49, 56, 63, 70, 75, 80, 85, 92, 99, 103, 108, 115, 120, 125, 130, 133, 138, 143, 148, 153, 156, 160, 167, 171, 178, 181, 186, 193, 198, 205, 210, 215, 222, 229, 232, 239, 242, 247, 252, 257, 262, 267, 270, 272, 277, 282, 287, 292, 297, 302, 305, 310, 314, 321, 328]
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

end Libp2p.GossipPeerUp.X86_64
