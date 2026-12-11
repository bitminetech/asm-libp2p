import X86.Semantics
import Reference.ShellAddress

namespace Libp2p.ShellAddress.X86_64

open X86
open ShellSockaddr (Layout familyPrefix)

def input (disp : Val) : Operand := .mem {base := some .rdi, disp}
def lengthOp (disp : Val) : Operand := .mem {base := some .rsi, disp}
def output (disp : Val) : Operand := .mem {base := some .rdx, disp}
def isMac (layout : Layout) : Bool := layout == .macos

def sites (layout : Layout) : List (List UInt8 × Instr) :=
  let headerEq v6 := familyPrefix layout v6
  let cmpFamily v6 :=
    let low := UInt8.ofNat (headerEq v6).toNat
    let high := UInt8.ofNat ((headerEq v6).toNat / 256)
    if isMac layout then
      ([0x3d, low, high, 0, 0], ⟨.bin .cmp .d (.reg .rax) (.imm ((headerEq v6).setWidth 64)), 5⟩)
    else
      ([0x83, 0xf8, low], ⟨.bin .cmp .d (.reg .rax) (.imm ((headerEq v6).setWidth 64)), 3⟩)
  let branch (opcode narrow wide : UInt8) :=
    let disp := if isMac layout then wide else narrow
    ([opcode, disp], ⟨if opcode == 0xeb then .jmp (.rel (disp.toBitVec.signExtend 64))
      else .jcc (if opcode == 0x74 then .e else .ne) (disp.toBitVec.signExtend 64), 2⟩)
  [([0x8b, 0x06], ⟨.mov .d (.reg .rax) (lengthOp 0), 2⟩),
   ([0x83, 0xf8, 0x10], ⟨.bin .cmp .d (.reg .rax) (.imm 16), 3⟩),
   branch 0x74 0x2c 0x2e,
   ([0x83, 0xf8, 0x1c], ⟨.bin .cmp .d (.reg .rax) (.imm 28), 3⟩),
   branch 0x75 0x5d 0x61,
   ([0x0f, 0xb7, 0x07], ⟨.movx .zero .d .w .rax (input 0), 3⟩),
   cmpFamily true,
   branch 0x75 0x55 0x57,
   ([0x48, 0x8b, 0x4f, 0x08], ⟨.mov .q (.reg .rcx) (input 8), 4⟩),
   ([0x4c, 0x8b, 0x47, 0x10], ⟨.mov .q (.reg .r8) (input 16), 4⟩),
   ([0x48, 0x85, 0xc9], ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩),
   branch 0x75 0x27 0x29,
   ([0x41, 0x81, 0xf8, 0x00, 0x00, 0xff, 0xff], ⟨.bin .cmp .d (.reg .r8) (.imm 0xffff0000), 7⟩),
   branch 0x75 0x1e 0x20,
   ([0x4c, 0x89, 0xc1], ⟨.mov .q (.reg .rcx) (.reg .r8), 3⟩),
   ([0x48, 0xc1, 0xe9, 0x20], ⟨.shift .shr .q (.reg .rcx) (.imm8 32), 4⟩),
   branch 0xeb 0x0b 0x0d,
   ([0x0f, 0xb7, 0x07], ⟨.movx .zero .d .w .rax (input 0), 3⟩),
   cmpFamily false,
   ([0x75, 0x2e], ⟨.jcc .ne 46, 2⟩),
   ([0x8b, 0x4f, 0x04], ⟨.mov .d (.reg .rcx) (input 4), 3⟩),
   ([0x45, 0x31, 0xc0], ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩),
   ([0xb8, 0x04, 0x00, 0x00, 0x00], ⟨.mov .d (.reg .rax) (.imm 4), 5⟩),
   ([0xeb, 0x05], ⟨.jmp (.rel 5), 2⟩),
   ([0xb8, 0x06, 0x00, 0x00, 0x00], ⟨.mov .d (.reg .rax) (.imm 6), 5⟩),
   ([0x44, 0x0f, 0xb7, 0x4f, 0x02], ⟨.movx .zero .d .w .r9 (input 2), 5⟩),
   ([0x66, 0x41, 0xc1, 0xc1, 0x08], ⟨.rot .rol .w (.reg .r9) (.imm8 8), 5⟩),
   ([0x48, 0x89, 0x02], ⟨.mov .q (output 0) (.reg .rax), 3⟩),
   ([0x4c, 0x89, 0x4a, 0x08], ⟨.mov .q (output 8) (.reg .r9), 4⟩),
   ([0x48, 0x89, 0x4a, 0x10], ⟨.mov .q (output 16) (.reg .rcx), 4⟩),
   ([0x4c, 0x89, 0x42, 0x18], ⟨.mov .q (output 24) (.reg .r8), 4⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩),
   ([0xb8, 0x02, 0x00, 0x00, 0x00], ⟨.mov .d (.reg .rax) (.imm 2), 5⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def path : PathKind → List Nat
  | .invalidExtent => List.range 5 ++ [33,34]
  | .invalidIPv4 => [0,1,2,17,18,19,33,34]
  | .invalidIPv6 => List.range 8 ++ [33,34]
  | .ipv4 => [0,1,2] ++ List.range' 17 7 ++ List.range' 25 8
  | .ipv6Nonzero => List.range 12 ++ List.range' 24 9
  | .ipv6Other => List.range 14 ++ List.range' 24 9
  | .mapped => List.range 17 ++ [21,22,23] ++ List.range' 25 8

def image (layout : Layout) : List UInt8 := (sites layout).flatMap Prod.fst

def offsets (layout : Layout) : List Nat :=
  if isMac layout then [0, 2, 5, 7, 10, 12, 15, 20, 22, 26, 30, 33, 35, 42, 44, 47, 51, 53, 56, 61, 63, 66, 69, 74, 76, 81, 86, 91, 94, 98, 102, 106, 108, 109, 114]
  else [0, 2, 5, 7, 10, 12, 15, 18, 20, 24, 28, 31, 33, 40, 42, 45, 49, 51, 54, 57, 59, 62, 65, 70, 72, 77, 82, 87, 90, 94, 98, 102, 104, 105, 110]

def instructions (layout : Layout) : List Instr := (sites layout).map Prod.snd

/-- Match only complete encodings in this program's scoped decode table. -/
def decode (layout : Layout) (bytes : List UInt8) : Option Instr :=
  ((sites layout).find? fun site => bytes.take site.1.length == site.1).map Prod.snd

theorem image_decode (layout : Layout) :
    (offsets layout).map (fun offset => decode layout ((image layout).drop offset)) = (instructions layout).map some := by
  cases layout <;> decide +kernel

def memoryImage (layout : Layout) (base : Val) (mem : Mem) : List UInt8 :=
  (List.range (image layout).length).map fun i => UInt8.ofBitVec (mem.read (base + BitVec.ofNat 64 i))

def ImageLoaded (layout : Layout) (base : Val) (mem : Mem) : Prop := memoryImage layout base mem = image layout

def fetch (layout : Layout) (base : Val) (s : Cpu) : Option Instr :=
  let offset := (s.rip - base).toNat
  if offset ∈ offsets layout then decode layout ((memoryImage layout base s.mem).drop offset) else none

theorem encoded_extents (layout : Layout) :
    ((offsets layout).zip (instructions layout)).map (fun site => site.1 + site.2.len) =
      (offsets layout).drop 1 ++ [(image layout).length] := by cases layout <;> decide +kernel

theorem fetch_site (layout : Layout) (base : Val) (s : Cpu) (i : Nat) (endImage : i < (offsets layout).length)
    (loaded : ImageLoaded layout base s.mem) (pc : s.rip = base + BitVec.ofNat 64 (offsets layout)[i]) :
    fetch layout base s = some (instructions layout)[i]! := by
  have inside : ∀ offset ∈ offsets layout, offset < 2^64 := by cases layout <;> decide +kernel
  have member : (offsets layout)[i] ∈ offsets layout := List.getElem_mem endImage
  have byteOffset : (s.rip - base).toNat = (offsets layout)[i] := by
    rw [pc, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (inside _ member)]
  have decoded := congrArg (fun is : List (Option Instr) => is[i]?) (image_decode layout)
  have fit : i < (instructions layout).length := by
    cases layout <;> exact endImage
  simp only [List.getElem?_map, List.getElem?_eq_getElem endImage, List.getElem?_eq_getElem fit,
    Option.map_some] at decoded
  unfold fetch
  rw [byteOffset, if_pos member, loaded]
  simpa [getElem!_pos, fit] using Option.some.inj decoded

end Libp2p.ShellAddress.X86_64
