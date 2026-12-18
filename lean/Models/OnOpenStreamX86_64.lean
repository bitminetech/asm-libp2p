import Requirements.PeerX86_64Equal
import X86.Semantics
import Reference.OnOpenStream

namespace Libp2p.OnOpenStream.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x48,0x81,0xec,0x98,0x00,0x00,0x00], ⟨.bin .sub .q (.reg .rsp) (.imm 152), 7⟩),
   ([0x48,0x89,0x7c,0x24,0x20], ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdi), 5⟩),
   ([0x48,0x89,0x74,0x24,0x28], ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rsi), 5⟩),
   ([0x48,0x89,0x54,0x24,0x30], ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdx), 5⟩),
   ([0x48,0xc7,0xc1,0x06,0x00,0x00,0x00], ⟨.mov .q (.reg .rcx) (.imm 6), 7⟩),
   ([0x48,0x89,0x4c,0x24,0x38], ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rcx), 5⟩),
   ([0x48,0x83,0xc6,0x10], ⟨.bin .add .q (.reg .rsi) (.imm 16), 4⟩),
   ([0x48,0x8d,0x54,0x24,0x58], ⟨.lea .q .rdx {base := some .rsp, disp := 88}, 5⟩),
   ([0xe8,0xd0,0x78,0xfe,0xff], ⟨.call (.rel (-100144)), 5⟩),
   ([0x4c,0x8b,0x44,0x24,0x58], ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 88}), 5⟩),
   ([0x4d,0x85,0xc0], ⟨.bin .test .q (.reg .r8) (.reg .r8), 3⟩),
   ([0x0f,0x84,0x20,0x01,0x00,0x00], ⟨.jcc .e 288, 6⟩),
   ([0x48,0x8b,0x7c,0x24,0x20], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 32}), 5⟩),
   ([0x49,0x01,0xf8], ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩),
   ([0x4d,0x8b,0x48,0x08], ⟨.mov .q (.reg .r9) (.mem {base := some .r8, disp := 8}), 4⟩),
   ([0x49,0xc7,0xc2,0x90,0x06,0x00,0x00], ⟨.mov .q (.reg .r10) (.imm 1680), 7⟩),
   ([0x4d,0x0f,0xaf,0xca], ⟨.imulr .q .r9 (.reg .r10) none, 4⟩),
   ([0x4c,0x8b,0x87,0x10,0x05,0x00,0x00], ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 1296}), 7⟩),
   ([0x4d,0x01,0xc8], ⟨.bin .add .q (.reg .r8) (.reg .r9), 3⟩),
   ([0x4c,0x89,0x44,0x24,0x40], ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .r8), 5⟩),
   ([0x49,0x01,0xf8], ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩),
   ([0x4d,0x8b,0x08], ⟨.mov .q (.reg .r9) (.mem {base := some .r8}), 3⟩),
   ([0x49,0xc1,0xe9,0x20], ⟨.shift .shr .q (.reg .r9) (.imm8 32), 4⟩),
   ([0x49,0x83,0xf9,0x06], ⟨.bin .cmp .q (.reg .r9) (.imm 6), 4⟩),
   ([0x0f,0x85,0xe6,0x00,0x00,0x00], ⟨.jcc .ne 230, 6⟩),
   ([0x48,0xc7,0xc1,0x04,0x00,0x00,0x00], ⟨.mov .q (.reg .rcx) (.imm 4), 7⟩),
   ([0x48,0x89,0x4c,0x24,0x38], ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rcx), 5⟩),
   ([0x48,0x8b,0x74,0x24,0x28], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 40}), 5⟩),
   ([0x4c,0x8b,0x4e,0x20], ⟨.mov .q (.reg .r9) (.mem {base := some .rsi, disp := 32}), 4⟩),
   ([0x4c,0x89,0x4c,0x24,0x50], ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .r9), 5⟩),
   ([0x49,0xc7,0xc2,0x88,0x00,0x00,0x00], ⟨.mov .q (.reg .r10) (.imm 136), 7⟩),
   ([0x4d,0x0f,0xaf,0xca], ⟨.imulr .q .r9 (.reg .r10) none, 4⟩),
   ([0x4c,0x89,0x4c,0x24,0x60], ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.reg .r9), 5⟩),
   ([0x48,0x8d,0x74,0x24,0x60], ⟨.lea .q .rsi {base := some .rsp, disp := 96}, 5⟩),
   ([0x48,0x8d,0x54,0x24,0x48], ⟨.lea .q .rdx {base := some .rsp, disp := 72}, 5⟩),
   ([0xe8,0xbf,0x01,0x00,0x00], ⟨.call (.rel (447)), 5⟩),
   ([0x48,0x8b,0x54,0x24,0x48], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 72}), 5⟩),
   ([0x48,0x85,0xd2], ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩),
   ([0x0f,0x84,0x9f,0x00,0x00,0x00], ⟨.jcc .e 159, 6⟩),
   ([0x48,0x8b,0x7c,0x24,0x20], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 32}), 5⟩),
   ([0x48,0x01,0xfa], ⟨.bin .add .q (.reg .rdx) (.reg .rdi), 3⟩),
   ([0x48,0x8b,0x74,0x24,0x28], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 40}), 5⟩),
   ([0x48,0x83,0xc6,0x28], ⟨.bin .add .q (.reg .rsi) (.imm 40), 4⟩),
   ([0x4c,0x8b,0x4c,0x24,0x60], ⟨.mov .q (.reg .r9) (.mem {base := some .rsp, disp := 96}), 5⟩),
   ([0x4c,0x89,0x4c,0x24,0x68], ⟨.mov .q (.mem {base := some .rsp, disp := 104}) (.reg .r9), 5⟩),
   ([0x4c,0x89,0x8c,0x24,0x80,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rsp, disp := 128}) (.reg .r9), 8⟩),
   ([0x48,0xc7,0xc1,0x00,0x00,0x00,0x00], ⟨.mov .q (.reg .rcx) (.imm 0), 7⟩),
   ([0x48,0x89,0x4c,0x24,0x58], ⟨.mov .q (.mem {base := some .rsp, disp := 88}) (.reg .rcx), 5⟩),
   ([0x48,0x89,0x4c,0x24,0x70], ⟨.mov .q (.mem {base := some .rsp, disp := 112}) (.reg .rcx), 5⟩),
   ([0x48,0x89,0x4c,0x24,0x78], ⟨.mov .q (.mem {base := some .rsp, disp := 120}) (.reg .rcx), 5⟩),
   ([0x48,0x8d,0x7c,0x24,0x58], ⟨.lea .q .rdi {base := some .rsp, disp := 88}, 5⟩),
   ([0xe8,0xde,0x6f,0xfe,0xff], ⟨.call (.rel (-102434)), 5⟩),
   ([0x4c,0x8b,0x44,0x24,0x40], ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 64}), 5⟩),
   ([0x4c,0x89,0x44,0x24,0x58], ⟨.mov .q (.mem {base := some .rsp, disp := 88}) (.reg .r8), 5⟩),
   ([0x48,0xc7,0xc1,0x03,0x00,0x00,0x00], ⟨.mov .q (.reg .rcx) (.imm 3), 7⟩),
   ([0x48,0x89,0x4c,0x24,0x60], ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.reg .rcx), 5⟩),
   ([0x48,0x8b,0x74,0x24,0x28], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 40}), 5⟩),
   ([0x48,0x8b,0x4e,0x18], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 24}), 4⟩),
   ([0x48,0x89,0x4c,0x24,0x68], ⟨.mov .q (.mem {base := some .rsp, disp := 104}) (.reg .rcx), 5⟩),
   ([0x4c,0x8b,0x44,0x24,0x48], ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 72}), 5⟩),
   ([0x4c,0x89,0x44,0x24,0x70], ⟨.mov .q (.mem {base := some .rsp, disp := 112}) (.reg .r8), 5⟩),
   ([0x4c,0x8b,0x44,0x24,0x50], ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 80}), 5⟩),
   ([0x4c,0x89,0x44,0x24,0x78], ⟨.mov .q (.mem {base := some .rsp, disp := 120}) (.reg .r8), 5⟩),
   ([0x48,0x8b,0x7c,0x24,0x20], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 32}), 5⟩),
   ([0x48,0x8d,0x74,0x24,0x58], ⟨.lea .q .rsi {base := some .rsp, disp := 88}, 5⟩),
   ([0x48,0x8d,0x94,0x24,0x80,0x00,0x00,0x00], ⟨.lea .q .rdx {base := some .rsp, disp := 128}, 8⟩),
   ([0xe8,0xdf,0x24,0x00,0x00], ⟨.call (.rel (9439)), 5⟩),
   ([0x48,0x8b,0x8c,0x24,0x80,0x00,0x00,0x00], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 128}), 8⟩),
   ([0x48,0x85,0xc9], ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩),
   ([0x75,0x59], ⟨.jcc .ne 89, 2⟩),
   ([0x48,0xc7,0xc1,0x20,0x00,0x00,0x00], ⟨.mov .q (.reg .rcx) (.imm 32), 7⟩),
   ([0x48,0x89,0x4c,0x24,0x58], ⟨.mov .q (.mem {base := some .rsp, disp := 88}) (.reg .rcx), 5⟩),
   ([0x48,0xc7,0xc1,0x0c,0x00,0x00,0x00], ⟨.mov .q (.reg .rcx) (.imm 12), 7⟩),
   ([0x48,0x89,0x4c,0x24,0x60], ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.reg .rcx), 5⟩),
   ([0x48,0x8b,0x7c,0x24,0x30], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 48}), 5⟩),
   ([0x48,0x8d,0x74,0x24,0x58], ⟨.lea .q .rsi {base := some .rsp, disp := 88}, 5⟩),
   ([0xe8,0xdb,0x75,0xfe,0xff], ⟨.call (.rel (-100901)), 5⟩),
   ([0x48,0x85,0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x75,0x2d], ⟨.jcc .ne 45, 2⟩),
   ([0x4c,0x8b,0x44,0x24,0x30], ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 48}), 5⟩),
   ([0x4d,0x8b,0x48,0x08], ⟨.mov .q (.reg .r9) (.mem {base := some .r8, disp := 8}), 4⟩),
   ([0x4d,0x8b,0x50,0x10], ⟨.mov .q (.reg .r10) (.mem {base := some .r8, disp := 16}), 4⟩),
   ([0x4d,0x01,0xc8], ⟨.bin .add .q (.reg .r8) (.reg .r9), 3⟩),
   ([0x4d,0x01,0xd0], ⟨.bin .add .q (.reg .r8) (.reg .r10), 3⟩),
   ([0x49,0x83,0xe8,0x20], ⟨.bin .sub .q (.reg .r8) (.imm 32), 4⟩),
   ([0x48,0x8b,0x74,0x24,0x28], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 40}), 5⟩),
   ([0x48,0x8b,0x4e,0x18], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 24}), 4⟩),
   ([0x49,0x89,0x48,0x10], ⟨.mov .q (.mem {base := some .r8, disp := 16}) (.reg .rcx), 4⟩),
   ([0x48,0x8b,0x4c,0x24,0x38], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 56}), 5⟩),
   ([0x49,0x89,0x48,0x18], ⟨.mov .q (.mem {base := some .r8, disp := 24}) (.reg .rcx), 4⟩),
   ([0x48,0xc7,0xc0,0x00,0x00,0x00,0x00], ⟨.mov .q (.reg .rax) (.imm 0), 7⟩),
   ([0x48,0x81,0xc4,0x98,0x00,0x00,0x00], ⟨.bin .add .q (.reg .rsp) (.imm 152), 7⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 7, 12, 17, 22, 29, 34, 38, 43, 48, 53, 56, 62, 67, 70, 74, 81, 85, 92, 95, 100, 103, 106, 110, 114, 120, 127, 132, 137, 141, 146, 153, 157, 162, 167, 172, 177, 182, 185, 191, 196, 199, 204, 208, 213, 218, 226, 233, 238, 243, 248, 253, 258, 263, 268, 275, 280, 285, 289, 294, 299, 304, 309, 314, 319, 324, 332, 337, 345, 348, 350, 357, 362, 369, 374, 379, 384, 389, 392, 394, 399, 403, 407, 410, 413, 417, 422, 426, 430, 435, 439, 446, 453]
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

@[reducible] def peerPlacement : Peer.X86_64.Placement := ⟨-0xc0, by decide +kernel⟩

end Libp2p.OnOpenStream.X86_64
