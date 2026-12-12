import X86.Semantics
import Reference.QConnBind

namespace Libp2p.QConnBind.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x48, 0x8b, 0x0e], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi}), 3⟩),
   ([0x48, 0x8b, 0x46, 0x08], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 8}), 4⟩),
   ([0x48, 0x89, 0x8c, 0x07, 0x80, 0x06, 0x00, 0x00], ⟨.mov .q (.mem {base := some .rdi, index := some .rax, disp := 1664}) (.reg .rcx), 8⟩),
   ([0x89, 0xc9], ⟨.mov .d (.reg .rcx) (.reg .rcx), 2⟩),
   ([0x48, 0x3b, 0x8f, 0x18, 0x05, 0x00, 0x00], ⟨.bin .cmp .q (.reg .rcx) (.mem {base := some .rdi, disp := 1304}), 7⟩),
   ([0x73, 0x1e], ⟨.jcc .ae 30, 2⟩),
   ([0x48, 0x2b, 0x87, 0x10, 0x05, 0x00, 0x00], ⟨.bin .sub .q (.reg .rax) (.mem {base := some .rdi, disp := 1296}), 7⟩),
   ([0x48, 0xc1, 0xe8, 0x04], ⟨.shift .shr .q (.reg .rax) (.imm8 4), 4⟩),
   ([0x69, 0xc0, 0xd9, 0x8f, 0xfd, 0xd8], ⟨.imulr .d .rax (.reg .rax) (some 0xffffffffd8fd8fd9), 6⟩),
   ([0x48, 0x8b, 0x97, 0xd8, 0x05, 0x00, 0x00], ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi, disp := 1496}), 7⟩),
   ([0x48, 0x01, 0xfa], ⟨.bin .add .q (.reg .rdx) (.reg .rdi), 3⟩),
   ([0x89, 0x04, 0x8a], ⟨.mov .d (.mem {base := some .rdx, index := some .rcx, scale := .s4}) (.reg .rax), 3⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 3, 7, 15, 17, 24, 26, 33, 37, 43, 50, 53, 56, 58]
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

end Libp2p.QConnBind.X86_64
