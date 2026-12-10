import X86.Semantics
import Reference.ShellPollSet

namespace Libp2p.ShellPollSet.X86_64

open X86


/-- Exact reached bytes and scoped decoder for the two native record layouts. -/
def loadIndex : List UInt8 × Instr :=
  ([0x48,0x8b,0x12], ⟨.mov .q (.reg .rdx) (.mem {base := some .rdx}), 3⟩)

def tailSites (events revents : Val) (eventsByte reventsByte : UInt8) :
    List (List UInt8 × Instr) :=
  [([0x0f,0xb7,0x36], ⟨.movx .zero .d .w .rsi (.mem {base := some .rsi}), 3⟩),
   ([0x66,0x89,0x71,eventsByte], ⟨.mov .w (.mem {base := some .rcx, disp := events}) (.reg .rsi), 4⟩),
   ([0x66,0xc7,0x41,reventsByte,0,0], ⟨.mov .w (.mem {base := some .rcx, disp := revents}) (.imm 0), 6⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def sites : Layout → List (List UInt8 × Instr)
  | .posix =>
    [loadIndex,
     ([0x48,0x8d,0x0c,0xd1], ⟨.lea .q .rcx {base := some .rcx, index := some .rdx, scale := .s8}, 4⟩),
     ([0x8b,0x3f], ⟨.mov .d (.reg .rdi) (.mem {base := some .rdi}), 2⟩),
     ([0x89,0x39], ⟨.mov .d (.mem {base := some .rcx}) (.reg .rdi), 2⟩)] ++ tailSites 4 6 4 6
  | .windows =>
    [loadIndex,
     ([0x48,0xc1,0xe2,0x04], ⟨.shift .shl .q (.reg .rdx) (.imm8 4), 4⟩),
     ([0x48,0x8d,0x0c,0x11], ⟨.lea .q .rcx {base := some .rcx, index := some .rdx}, 4⟩),
     ([0x48,0x8b,0x3f], ⟨.mov .q (.reg .rdi) (.mem {base := some .rdi}), 3⟩),
     ([0x48,0x89,0x39], ⟨.mov .q (.mem {base := some .rcx}) (.reg .rdi), 3⟩)] ++ tailSites 8 10 8 10

def image (layout : Layout) : List UInt8 := (sites layout).flatMap Prod.fst

def offsets : Layout → List Nat
  | .posix => [0,3,7,9,11,14,18,24,26]
  | .windows => [0,3,7,11,14,17,20,24,30,32]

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
  have fit : i < (instructions layout).length := by cases layout <;> exact endImage
  simp only [List.getElem?_map, List.getElem?_eq_getElem endImage, List.getElem?_eq_getElem fit,
    Option.map_some] at decoded
  unfold fetch
  rw [byteOffset, if_pos member, loaded]
  simpa [getElem!_pos, fit] using Option.some.inj decoded

end Libp2p.ShellPollSet.X86_64
