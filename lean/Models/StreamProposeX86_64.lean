import X86.Semantics
import Reference.StreamPropose
import Models.HeapFreeX86_64Contract

namespace Libp2p.StreamPropose.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x48,0x83,0xec,0x48], ⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩),
   ([0x48,0x8b,0x06], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩),
   ([0x48,0x89,0x7c,0x24,0x20], ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdi), 5⟩),
   ([0x48,0x89,0x44,0x24,0x28], ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rax), 5⟩),
   ([0x48,0x01,0xf8], ⟨.bin .add .q (.reg .rax) (.reg .rdi), 3⟩),
   ([0x48,0x8b,0x88,0x20,0x01,0x00,0x00], ⟨.mov .q (.reg .rcx) (.mem {base := some .rax, disp := 288}), 7⟩),
   ([0x48,0x85,0xc9], ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩),
   ([0x75,0x37], ⟨.jcc .ne (55), 2⟩),
   ([0x48,0x8d,0xb0,0x30,0x01,0x00,0x00], ⟨.lea .q .rsi {base := some .rax, disp := 304}, 7⟩),
   ([0x48,0x8d,0xbf,0x08,0x02,0x00,0x00], ⟨.lea .q .rdi {base := some .rdi, disp := 520}, 7⟩),
   ([0x48,0x8d,0x54,0x24,0x38], ⟨.lea .q .rdx {base := some .rsp, disp := 56}, 5⟩),
   ([0xe8,0x58,0xfc,0xff,0xff], ⟨.call (.rel (-936)), 5⟩),
   ([0x48,0x8b,0x7c,0x24,0x20], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 32}), 5⟩),
   ([0x48,0xc7,0x44,0x24,0x30,0x0f,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.imm 15), 9⟩),
   ([0x48,0x8d,0x74,0x24,0x28], ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩),
   ([0x48,0x8d,0x54,0x24,0x38], ⟨.lea .q .rdx {base := some .rsp, disp := 56}, 5⟩),
   ([0xe8,0x9b,0xfd,0xff,0xff], ⟨.call (.rel (-613)), 5⟩),
   ([0xeb,0x20], ⟨.jmp (.rel (32)), 2⟩),
   ([0x48,0x8b,0x90,0x30,0x01,0x00,0x00], ⟨.mov .q (.reg .rdx) (.mem {base := some .rax, disp := 304}), 7⟩),
   ([0x48,0x69,0xd2,0x88,0x00,0x00,0x00], ⟨.imulr .q .rdx (.reg .rdx) (some 136), 7⟩),
   ([0x48,0x01,0xd1], ⟨.bin .add .q (.reg .rcx) (.reg .rdx), 3⟩),
   ([0x48,0x89,0x4c,0x24,0x30], ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rcx), 5⟩),
   ([0x48,0x8d,0x74,0x24,0x28], ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩),
   ([0xe8,0xf9,0xfd,0xff,0xff], ⟨.call (.rel (-519)), 5⟩),
   ([0x48,0x83,0xc4,0x48], ⟨.bin .add .q (.reg .rsp) (.imm 72), 4⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 4, 7, 12, 17, 20, 27, 30, 32, 39, 46, 51, 56, 61, 70, 75, 80, 85, 87, 94, 101, 104, 109, 114, 119, 123]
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

end Libp2p.StreamPropose.X86_64
