import X86.Semantics
import Reference.ConnOut
import Models.MsPutX86_64Contract

namespace Libp2p.ConnOut.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x48,0x81,0xec,0xa8,0x00,0x00,0x00], ⟨.bin .sub .q (.reg .rsp) (.imm 168), 7⟩),
   ([0x48,0x89,0x3c,0x24], ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi), 4⟩),
   ([0x48,0x89,0xd7], ⟨.mov .q (.reg .rdi) (.reg .rdx), 3⟩),
   ([0x48,0x8d,0x54,0x24,0x10], ⟨.lea .q .rdx {base := some .rsp, disp := 16}, 5⟩),
   ([0xe8,0x78,0xf9,0xff,0xff], ⟨.call (.rel (-1672)), 5⟩),
   ([0x48,0x8b,0x3c,0x24], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩),
   ([0x48,0x8d,0x74,0x24,0x10], ⟨.lea .q .rsi {base := some .rsp, disp := 16}, 5⟩),
   ([0x48,0x8d,0x54,0x24,0x08], ⟨.lea .q .rdx {base := some .rsp, disp := 8}, 5⟩),
   ([0xe8,0xf5,0xc3,0xff,0xff], ⟨.call (.rel (-15371)), 5⟩),
   ([0x48,0x85,0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x75,0x36], ⟨.jcc .ne 54, 2⟩),
   ([0x4c,0x8b,0x0c,0x24], ⟨.mov .q (.reg .r9) (.mem {base := some .rsp}), 4⟩),
   ([0x4c,0x8b,0x44,0x24,0x08], ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 8}), 5⟩),
   ([0x49,0x81,0xc1,0xa0,0x00,0x00,0x00], ⟨.bin .add .q (.reg .r9) (.imm 160), 7⟩),
   ([0x4d,0x01,0xc1], ⟨.bin .add .q (.reg .r9) (.reg .r8), 3⟩),
   ([0x48,0x8d,0x74,0x24,0x18], ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩),
   ([0x48,0x8b,0x4c,0x24,0x10], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 16}), 5⟩),
   ([0xba,0x00,0x00,0x00,0x00], ⟨.mov .d (.reg .rdx) (.imm 0), 5⟩),
   ([0x48,0x39,0xca], ⟨.bin .cmp .q (.reg .rdx) (.reg .rcx), 3⟩),
   ([0x74,0x0f], ⟨.jcc .e 15, 2⟩),
   ([0x4c,0x0f,0xb6,0x04,0x16], ⟨.movx .zero .q .b .r8 (.mem {base := some .rsi, index := some .rdx}), 5⟩),
   ([0x45,0x88,0x04,0x11], ⟨.mov .b (.mem {base := some .r9, index := some .rdx}) (.reg .r8), 4⟩),
   ([0x48,0x83,0xc2,0x01], ⟨.bin .add .q (.reg .rdx) (.imm 1), 4⟩),
   ([0xeb,0xec], ⟨.jmp (.rel (-20)), 2⟩),
   ([0x48,0x81,0xc4,0xa8,0x00,0x00,0x00], ⟨.bin .add .q (.reg .rsp) (.imm 168), 7⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 7, 11, 14, 19, 24, 28, 33, 38, 43, 46, 48, 52, 57, 64, 67, 72, 77, 82, 85, 87, 92, 96, 100, 102, 109]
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

end Libp2p.ConnOut.X86_64
