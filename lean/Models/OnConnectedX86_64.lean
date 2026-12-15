import X86.Semantics
import Reference.OnConnected
import Models.HeapFreeX86_64Contract

namespace Libp2p.OnConnected.X86_64

open X86

def sites : List (List UInt8 × Instr) :=
  [([0x4c,0x8b,0x42,0x10], ⟨.mov .q (.reg .r8) (.mem {base := some .rdx, disp := 16}), 4⟩),
   ([0x45,0x89,0xc1], ⟨.mov .d (.reg .r9) (.reg .r8), 3⟩),
   ([0x4c,0x3b,0x8f,0x18,0x05,0x00,0x00], ⟨.bin .cmp .q (.reg .r9) (.mem {base := some .rdi, disp := 1304}), 7⟩),
   ([0x0f,0x83,0x91,0x00,0x00,0x00], ⟨.jcc .ae 145, 6⟩),
   ([0x4d,0x69,0xc9,0x90,0x06,0x00,0x00], ⟨.imulr .q .r9 (.reg .r9) (some 1680), 7⟩),
   ([0x4c,0x03,0x8f,0x10,0x05,0x00,0x00], ⟨.bin .add .q (.reg .r9) (.mem {base := some .rdi, disp := 1296}), 7⟩),
   ([0x4c,0x01,0xcf], ⟨.bin .add .q (.reg .rdi) (.reg .r9), 3⟩),
   ([0x4c,0x8b,0x17], ⟨.mov .q (.reg .r10) (.mem {base := some .rdi}), 3⟩),
   ([0x49,0xc1,0xe8,0x20], ⟨.shift .shr .q (.reg .r8) (.imm8 32), 4⟩),
   ([0xb9,0x01,0x00,0x00,0x00], ⟨.mov .d (.reg .rcx) (.imm 1), 5⟩),
   ([0x48,0xc1,0xe1,0x20], ⟨.shift .shl .q (.reg .rcx) (.imm8 32), 4⟩),
   ([0x49,0x09,0xc8], ⟨.bin .or .q (.reg .r8) (.reg .rcx), 3⟩),
   ([0x4d,0x39,0xc2], ⟨.bin .cmp .q (.reg .r10) (.reg .r8), 3⟩),
   ([0x75,0x68], ⟨.jcc .ne 104, 2⟩),
   ([0x48,0x8b,0x47,0x08], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 8}), 4⟩),
   ([0x48,0xa9,0x00,0x04,0x00,0x00], ⟨.bin .test .q (.reg .rax) (.imm 1024), 6⟩),
   ([0x75,0x5c], ⟨.jcc .ne 92, 2⟩),
   ([0x4c,0x8b,0x87,0x98,0x00,0x00,0x00], ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 152}), 7⟩),
   ([0x49,0x81,0xf8,0xe4,0x02,0x00,0x00], ⟨.bin .cmp .q (.reg .r8) (.imm 740), 7⟩),
   ([0x77,0x46], ⟨.jcc .a 70, 2⟩),
   ([0x48,0x01,0xc9], ⟨.bin .add .q (.reg .rcx) (.reg .rcx), 3⟩),
   ([0x49,0x09,0xca], ⟨.bin .or .q (.reg .r10) (.reg .rcx), 3⟩),
   ([0x4c,0x89,0x17], ⟨.mov .q (.mem {base := some .rdi}) (.reg .r10), 3⟩),
   ([0x48,0x83,0xc8,0x10], ⟨.bin .or .q (.reg .rax) (.imm 16), 4⟩),
   ([0x48,0x89,0x47,0x08], ⟨.mov .q (.mem {base := some .rdi, disp := 8}) (.reg .rax), 4⟩),
   ([0x49,0x8d,0x48,0x1c], ⟨.lea .q .rcx {base := some .r8, disp := 28}, 4⟩),
   ([0x48,0x89,0x8f,0x98,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rdi, disp := 152}) (.reg .rcx), 7⟩),
   ([0x48,0x89,0x8f,0x58,0x06,0x00,0x00], ⟨.mov .q (.mem {base := some .rdi, disp := 1624}) (.reg .rcx), 7⟩),
   ([0x4e,0x8d,0x8c,0x07,0xa0,0x00,0x00,0x00], ⟨.lea .q .r9 {base := some .rdi, index := some .r8, disp := 160}, 8⟩),
   ([0xb9,0x1c,0x00,0x00,0x00], ⟨.mov .d (.reg .rcx) (.imm 28), 5⟩),
   ([0x31,0xd2], ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩),
   ([0x48,0x39,0xca], ⟨.bin .cmp .q (.reg .rdx) (.reg .rcx), 3⟩),
   ([0x74,0x15], ⟨.jcc .e 21, 2⟩),
   ([0x4c,0x0f,0xb6,0x04,0x16], ⟨.movx .zero .q .b .r8 (.mem {base := some .rsi, index := some .rdx}), 5⟩),
   ([0x45,0x88,0x04,0x11], ⟨.mov .b (.mem {base := some .r9, index := some .rdx}) (.reg .r8), 4⟩),
   ([0x48,0x83,0xc2,0x01], ⟨.bin .add .q (.reg .rdx) (.imm 1), 4⟩),
   ([0xeb,0xec], ⟨.jmp (.rel (-20)), 2⟩),
   ([0xb8,0x01,0x00,0x00,0x00], ⟨.mov .d (.reg .rax) (.imm 1), 5⟩),
   ([0xc3], ⟨.ret, 1⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 4, 7, 14, 20, 27, 34, 37, 40, 44, 49, 53, 56, 59, 61, 65, 71, 73, 80, 87, 89, 92, 95, 98, 102, 106, 110, 117, 124, 132, 137, 139, 142, 144, 149, 153, 157, 159, 164, 165, 167]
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

end Libp2p.OnConnected.X86_64
