import X86.Semantics
import Reference.OnDisconnect
import Models.HeapFreeX86_64Contract

namespace Libp2p.OnDisconnect.X86_64

open X86

def sites : List (List UInt8 × Instr) :=
  [([0x48,0x83,0xec,0x68], ⟨.bin .sub .q (.reg .rsp) (.imm 104), 4⟩),
   ([0x48,0x89,0x7c,0x24,0x10], ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rdi), 5⟩),
   ([0x48,0x89,0x54,0x24,0x18], ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rdx), 5⟩),
   ([0x48,0x89,0x4c,0x24,0x20], ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rcx), 5⟩),
   ([0x48,0x89,0x74,0x24,0x38], ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rsi), 5⟩),
   ([0x48,0x8d,0x54,0x24,0x30], ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩),
   ([0xe8,0x0e,0x9d,0xff,0xff], ⟨.call (.rel (-25330)), 5⟩),
   ([0x4c,0x8b,0x44,0x24,0x30], ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 48}), 5⟩),
   ([0x49,0x83,0xf8,0x00], ⟨.bin .cmp .q (.reg .r8) (.imm 0), 4⟩),
   ([0x0f,0x84,0x94,0x00,0x00,0x00], ⟨.jcc .e (148), 6⟩),
   ([0x48,0x8b,0x7c,0x24,0x10], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 16}), 5⟩),
   ([0x49,0x01,0xf8], ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩),
   ([0x4d,0x8b,0x40,0x08], ⟨.mov .q (.reg .r8) (.mem {base := some .r8, disp := 8}), 4⟩),
   ([0x49,0xc7,0xc1,0x90,0x06,0x00,0x00], ⟨.mov .q (.reg .r9) (.imm 1680), 7⟩),
   ([0x4d,0x0f,0xaf,0xc1], ⟨.imulr .q .r8 (.reg .r9) none, 4⟩),
   ([0x4c,0x8b,0x8f,0x10,0x05,0x00,0x00], ⟨.mov .q (.reg .r9) (.mem {base := some .rdi, disp := 1296}), 7⟩),
   ([0x4d,0x01,0xc8], ⟨.bin .add .q (.reg .r8) (.reg .r9), 3⟩),
   ([0x4c,0x89,0x44,0x24,0x48], ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .r8), 5⟩),
   ([0x48,0x8b,0x74,0x24,0x38], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 56}), 5⟩),
   ([0x4c,0x8b,0x0e], ⟨.mov .q (.reg .r9) (.mem {base := some .rsi}), 3⟩),
   ([0x49,0xc1,0xe1,0x20], ⟨.shift .shl .q (.reg .r9) (.imm8 32), 4⟩),
   ([0x49,0xc1,0xe9,0x20], ⟨.shift .shr .q (.reg .r9) (.imm8 32), 4⟩),
   ([0x4c,0x89,0x4c,0x24,0x40], ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .r9), 5⟩),
   ([0x49,0xc7,0xc1,0x07,0x00,0x00,0x00], ⟨.mov .q (.reg .r9) (.imm 7), 7⟩),
   ([0x4c,0x89,0x4c,0x24,0x28], ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .r9), 5⟩),
   ([0x48,0x8b,0x7c,0x24,0x10], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 16}), 5⟩),
   ([0x48,0x8d,0x74,0x24,0x40], ⟨.lea .q .rsi {base := some .rsp, disp := 64}, 5⟩),
   ([0x48,0x8d,0x54,0x24,0x50], ⟨.lea .q .rdx {base := some .rsp, disp := 80}, 5⟩),
   ([0xe8,0x24,0x14,0x00,0x00], ⟨.call (.rel (5156)), 5⟩),
   ([0x4c,0x8b,0x44,0x24,0x50], ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 80}), 5⟩),
   ([0x49,0x83,0xf8,0x00], ⟨.bin .cmp .q (.reg .r8) (.imm 0), 4⟩),
   ([0x75,0x05], ⟨.jcc .ne (5), 2⟩),
   ([0x4c,0x8b,0x44,0x24,0x48], ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 72}), 5⟩),
   ([0x4c,0x89,0x44,0x24,0x30], ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .r8), 5⟩),
   ([0x48,0x8b,0x7c,0x24,0x10], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 16}), 5⟩),
   ([0x48,0x8d,0x74,0x24,0x28], ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩),
   ([0x48,0x8b,0x54,0x24,0x18], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 24}), 5⟩),
   ([0x48,0x8b,0x4c,0x24,0x20], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 32}), 5⟩),
   ([0xe8,0xf6,0x00,0x00,0x00], ⟨.call (.rel (246)), 5⟩),
   ([0x4c,0x8b,0x44,0x24,0x50], ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 80}), 5⟩),
   ([0x49,0x83,0xf8,0x00], ⟨.bin .cmp .q (.reg .r8) (.imm 0), 4⟩),
   ([0x75,0xb3], ⟨.jcc .ne (-77), 2⟩),
   ([0x48,0xc7,0xc0,0x00,0x00,0x00,0x00], ⟨.mov .q (.reg .rax) (.imm 0), 7⟩),
   ([0x48,0x83,0xc4,0x68], ⟨.bin .add .q (.reg .rsp) (.imm 104), 4⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 4, 9, 14, 19, 24, 29, 34, 39, 43, 49, 54, 57, 61, 68, 72, 79, 82, 87, 92, 95, 99, 103, 108, 115, 120, 125, 130, 135, 140, 145, 149, 151, 156, 161, 166, 171, 176, 181, 186, 191, 195, 197, 204, 208]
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

end Libp2p.OnDisconnect.X86_64
