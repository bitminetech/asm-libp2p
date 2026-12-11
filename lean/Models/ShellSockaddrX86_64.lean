import X86.Semantics
import Reference.ShellSockaddr

namespace Libp2p.ShellSockaddr.X86_64

open X86


def fromAddress (offset : Val) : Operand := .mem {base := some .rdi, disp := offset}

def toAddress (offset : Val) : Operand := .mem {base := some .rsi, disp := offset}
def toLength : Operand := .mem {base := some .rdx}

def sites (layout : Layout) : List (List UInt8 × Instr) :=
  let familyStore v6 :=
    let value := familyPrefix layout v6
    ([0x66, 0xc7, 6, UInt8.ofNat value.toNat, UInt8.ofNat (value.toNat / 256)],
      ⟨.mov .w (toAddress 0) (.imm (value.setWidth 64)), 5⟩)
  [([0x48, 0x8b, 0x0f], ⟨.mov .q (.reg .rcx) (fromAddress 0), 3⟩),
   ([0x4c, 0x8b, 0x47, 0x08], ⟨.mov .q (.reg .r8) (fromAddress 8), 4⟩),
   ([0x66, 0x41, 0xc1, 0xc0, 0x08], ⟨.rot .rol .w (.reg .r8) (.imm8 8), 5⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x48, 0x89, 0x06], ⟨.mov .q (toAddress 0) (.reg .rax), 3⟩),
   ([0x48, 0x89, 0x46, 0x08], ⟨.mov .q (toAddress 8) (.reg .rax), 4⟩),
   ([0x48, 0x89, 0x46, 0x10], ⟨.mov .q (toAddress 16) (.reg .rax), 4⟩),
   ([0x48, 0x89, 0x46, 0x18], ⟨.mov .q (toAddress 24) (.reg .rax), 4⟩),
   ([0x48, 0x83, 0xf9, 0x06], ⟨.bin .cmp .q (.reg .rcx) (.imm 6), 4⟩),
   ([0x74, 0x1a], ⟨.jcc .e 26, 2⟩),
   familyStore false,
   ([0x66, 0x44, 0x89, 0x46, 0x02], ⟨.mov .w (toAddress 2) (.reg .r8), 5⟩),
   ([0x8b, 0x47, 0x10], ⟨.mov .d (.reg .rax) (fromAddress 16), 3⟩),
   ([0x89, 0x46, 0x04], ⟨.mov .d (toAddress 4) (.reg .rax), 3⟩),
   ([0x48, 0xc7, 0x02, 0x10, 0x00, 0x00, 0x00], ⟨.mov .q toLength (.imm 16), 7⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩),
   familyStore true,
   ([0x66, 0x44, 0x89, 0x46, 0x02], ⟨.mov .w (toAddress 2) (.reg .r8), 5⟩),
   ([0x48, 0x8b, 0x47, 0x10], ⟨.mov .q (.reg .rax) (fromAddress 16), 4⟩),
   ([0x48, 0x89, 0x46, 0x08], ⟨.mov .q (toAddress 8) (.reg .rax), 4⟩),
   ([0x48, 0x8b, 0x47, 0x18], ⟨.mov .q (.reg .rax) (fromAddress 24), 4⟩),
   ([0x48, 0x89, 0x46, 0x10], ⟨.mov .q (toAddress 16) (.reg .rax), 4⟩),
   ([0x48, 0xc7, 0x02, 0x1c, 0x00, 0x00, 0x00], ⟨.mov .q toLength (.imm 28), 7⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def path (v6 : Bool) : List Nat :=
  List.range 10 ++ if v6 then List.range' 17 9 else List.range' 10 7

def image (layout : Layout) : List UInt8 := (sites layout).flatMap Prod.fst

def offsets : List Nat := [0, 3, 7, 12, 14, 17, 21, 25, 29, 33, 35, 40, 45, 48, 51, 58, 60,
    61, 66, 71, 75, 79, 83, 87, 94, 96]

def instructions (layout : Layout) : List Instr := (sites layout).map Prod.snd

/-- Match only complete encodings in this program's scoped decode table. -/
def decode (layout : Layout) (bytes : List UInt8) : Option Instr :=
  ((sites layout).find? fun site => bytes.take site.1.length == site.1).map Prod.snd

theorem image_decode (layout : Layout) :
    (offsets).map (fun offset => decode layout ((image layout).drop offset)) = (instructions layout).map some := by
  cases layout <;> decide +kernel

def memoryImage (layout : Layout) (base : Val) (mem : Mem) : List UInt8 :=
  (List.range (image layout).length).map fun i => UInt8.ofBitVec (mem.read (base + BitVec.ofNat 64 i))

def ImageLoaded (layout : Layout) (base : Val) (mem : Mem) : Prop := memoryImage layout base mem = image layout

def fetch (layout : Layout) (base : Val) (s : Cpu) : Option Instr :=
  let offset := (s.rip - base).toNat
  if offset ∈ offsets then decode layout ((memoryImage layout base s.mem).drop offset) else none

theorem encoded_extents (layout : Layout) :
    ((offsets).zip (instructions layout)).map (fun site => site.1 + site.2.len) =
      (offsets).drop 1 ++ [(image layout).length] := by cases layout <;> decide +kernel

theorem fetch_site (layout : Layout) (base : Val) (s : Cpu) (i : Nat) (endImage : i < (offsets).length)
    (loaded : ImageLoaded layout base s.mem) (pc : s.rip = base + BitVec.ofNat 64 (offsets)[i]) :
    fetch layout base s = some (instructions layout)[i]! := by
  have inside : ∀ offset ∈ offsets, offset < 2^64 := by decide +kernel
  have member : (offsets)[i] ∈ offsets := List.getElem_mem endImage
  have byteOffset : (s.rip - base).toNat = (offsets)[i] := by
    rw [pc, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (inside _ member)]
  have decoded := congrArg (fun is : List (Option Instr) => is[i]?) (image_decode layout)
  have fit : i < (instructions layout).length := endImage
  simp only [List.getElem?_map, List.getElem?_eq_getElem endImage, List.getElem?_eq_getElem fit,
    Option.map_some] at decoded
  unfold fetch
  rw [byteOffset, if_pos member, loaded]
  simpa [getElem!_pos, fit] using Option.some.inj decoded

end Libp2p.ShellSockaddr.X86_64
