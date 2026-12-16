import X86.Semantics
import Reference.StreamMsProto
import Models.HeapFreeX86_64Contract

namespace Libp2p.StreamMsProto.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x48,0x81,0xec,0xd8,0x00,0x00,0x00], ⟨.bin .sub .q (.reg .rsp) (.imm 216), 7⟩),
   ([0x48,0x8b,0x06], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩),
   ([0x48,0x89,0x7c,0x24,0x20], ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdi), 5⟩),
   ([0x48,0x89,0x44,0x24,0x28], ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rax), 5⟩),
   ([0x48,0x8b,0x76,0x08], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi, disp := 8}), 4⟩),
   ([0x48,0x01,0xfe], ⟨.bin .add .q (.reg .rsi) (.reg .rdi), 3⟩),
   ([0x48,0x8b,0x06], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩),
   ([0x48,0x89,0x44,0x24,0x30], ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rax), 5⟩),
   ([0x48,0xc7,0x44,0x24,0x38,0x00,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.imm 0), 9⟩),
   ([0x48,0x83,0xc6,0x08], ⟨.bin .add .q (.reg .rsi) (.imm 8), 4⟩),
   ([0x48,0x8d,0x7c,0x24,0x30], ⟨.lea .q .rdi {base := some .rsp, disp := 48}, 5⟩),
   ([0x48,0x8d,0x54,0x24,0x40], ⟨.lea .q .rdx {base := some .rsp, disp := 64}, 5⟩),
   ([0xe8,0x81,0xd9,0xff,0xff], ⟨.call (.rel (-9855)), 5⟩),
   ([0x48,0x8b,0x7c,0x24,0x20], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 32}), 5⟩),
   ([0x48,0x8b,0x44,0x24,0x28], ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩),
   ([0x48,0x8b,0x4c,0x24,0x40], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 64}), 5⟩),
   ([0x48,0xc7,0x44,0x24,0x30,0x00,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.imm 0), 9⟩),
   ([0x48,0x89,0x4c,0x24,0x38], ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rcx), 5⟩),
   ([0x48,0x89,0x44,0x24,0x40], ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rax), 5⟩),
   ([0x48,0x8d,0x74,0x24,0x30], ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩),
   ([0x48,0x8d,0x54,0x24,0x48], ⟨.lea .q .rdx {base := some .rsp, disp := 72}, 5⟩),
   ([0xe8,0x50,0x1c,0x01,0x00], ⟨.call (.rel (72784)), 5⟩),
   ([0x48,0x81,0xc4,0xd8,0x00,0x00,0x00], ⟨.bin .add .q (.reg .rsp) (.imm 216), 7⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 7, 10, 15, 20, 24, 27, 30, 35, 44, 48, 53, 58, 63, 68, 73, 78, 87, 92, 97, 102, 107, 112, 119]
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

end Libp2p.StreamMsProto.X86_64
