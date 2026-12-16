import X86.Semantics
import Reference.GSPush
import Models.HeapFreeX86_64Contract

namespace Libp2p.GSPush.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x48,0x83,0xec,0x08], ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩),
   ([0x48,0x8b,0x46,0x08], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 8}), 4⟩),
   ([0x48,0x01,0xf8], ⟨.bin .add .q (.reg .rax) (.reg .rdi), 3⟩),
   ([0x48,0x8b,0x08], ⟨.mov .q (.reg .rcx) (.mem {base := some .rax}), 3⟩),
   ([0x48,0xc1,0xe9,0x20], ⟨.shift .shr .q (.reg .rcx) (.imm8 32), 4⟩),
   ([0x48,0x83,0xf9,0x01], ⟨.bin .cmp .q (.reg .rcx) (.imm 1), 4⟩),
   ([0x75,0x73], ⟨.jcc .ne (115), 2⟩),
   ([0x48,0x8b,0x48,0x48], ⟨.mov .q (.reg .rcx) (.mem {base := some .rax, disp := 72}), 4⟩),
   ([0x48,0xf7,0xc1,0x02,0x00,0x00,0x00], ⟨.bin .test .q (.reg .rcx) (.imm 2), 7⟩),
   ([0x74,0x66], ⟨.jcc .e (102), 2⟩),
   ([0x48,0x8b,0x48,0x50], ⟨.mov .q (.reg .rcx) (.mem {base := some .rax, disp := 80}), 4⟩),
   ([0x48,0x83,0xf9,0xff], ⟨.bin .cmp .q (.reg .rcx) (.imm (-1)), 4⟩),
   ([0x74,0x5c], ⟨.jcc .e (92), 2⟩),
   ([0x48,0x8b,0x87,0x20,0x05,0x00,0x00], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 1312}), 7⟩),
   ([0x48,0x69,0xc9,0x70,0x01,0x00,0x00], ⟨.imulr .q .rcx (.reg .rcx) (some 368), 7⟩),
   ([0x48,0x01,0xc8], ⟨.bin .add .q (.reg .rax) (.reg .rcx), 3⟩),
   ([0x48,0x01,0xf8], ⟨.bin .add .q (.reg .rax) (.reg .rdi), 3⟩),
   ([0x48,0x8b,0x48,0x68], ⟨.mov .q (.reg .rcx) (.mem {base := some .rax, disp := 104}), 4⟩),
   ([0x48,0x8b,0x97,0xd0,0x02,0x00,0x00], ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi, disp := 720}), 7⟩),
   ([0x48,0x39,0xd1], ⟨.bin .cmp .q (.reg .rcx) (.reg .rdx), 3⟩),
   ([0x77,0x38], ⟨.jcc .a (56), 2⟩),
   ([0x48,0x8b,0x16], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi}), 3⟩),
   ([0x4c,0x8d,0x04,0x17], ⟨.lea .q .r8 {base := some .rdi, index := some .rdx}, 4⟩),
   ([0x4d,0x8b,0x40,0x08], ⟨.mov .q (.reg .r8) (.mem {base := some .r8, disp := 8}), 4⟩),
   ([0x4c,0x01,0xc1], ⟨.bin .add .q (.reg .rcx) (.reg .r8), 3⟩),
   ([0x4c,0x8b,0x48,0x60], ⟨.mov .q (.reg .r9) (.mem {base := some .rax, disp := 96}), 4⟩),
   ([0x49,0x83,0xf9,0xff], ⟨.bin .cmp .q (.reg .r9) (.imm (-1)), 4⟩),
   ([0x74,0x05], ⟨.jcc .e (5), 2⟩),
   ([0x49,0x01,0xf9], ⟨.bin .add .q (.reg .r9) (.reg .rdi), 3⟩),
   ([0xeb,0x04], ⟨.jmp (.rel (4)), 2⟩),
   ([0x4c,0x8d,0x48,0x58], ⟨.lea .q .r9 {base := some .rax, disp := 88}, 4⟩),
   ([0x49,0x89,0x11], ⟨.mov .q (.mem {base := some .r9}) (.reg .rdx), 3⟩),
   ([0x48,0x89,0x50,0x60], ⟨.mov .q (.mem {base := some .rax, disp := 96}) (.reg .rdx), 4⟩),
   ([0x48,0x89,0x48,0x68], ⟨.mov .q (.mem {base := some .rax, disp := 104}) (.reg .rcx), 4⟩),
   ([0x48,0xc7,0x46,0x08,0x01,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rsi, disp := 8}) (.imm 1), 8⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xeb,0x0d], ⟨.jmp (.rel (13)), 2⟩),
   ([0x48,0xc7,0x46,0x08,0x00,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rsi, disp := 8}) (.imm 0), 8⟩),
   ([0xe8,0x58,0x30,0xff,0xff], ⟨.call (.rel (-53160)), 5⟩),
   ([0x48,0x83,0xc4,0x08], ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 4, 8, 11, 14, 18, 22, 24, 28, 35, 37, 41, 45, 47, 54, 61, 64, 67, 71, 78, 81, 83, 86, 90, 94, 97, 101, 105, 107, 110, 112, 116, 119, 123, 127, 135, 137, 139, 147, 152, 156]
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

end Libp2p.GSPush.X86_64
