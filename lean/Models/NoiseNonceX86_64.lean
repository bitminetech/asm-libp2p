import Models.NoiseNonce
import Models.VarintLengthX86_64Trace

namespace Libp2p.NoiseNonce.X86_64
open X86
open Libp2p.VarintLength.X86_64 (Observation observe)

def image : List UInt8 :=
  [0x48, 0x8b, 0x17, 0x48, 0x89, 0xd1, 0x48, 0xc1, 0xe1, 0x20, 0x48, 0x89, 0x0e,
   0x48, 0xc1, 0xea, 0x20, 0x48, 0x89, 0x56, 0x08, 0x31, 0xc0, 0xc3]

def load : Instr := ⟨.mov .q (.reg .rdx) (.mem { base := some .rdi }), 3⟩
def copyReg : Instr := ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩
def shiftLeft : Instr := ⟨.shift .shl .q (.reg .rcx) (.imm8 32), 4⟩
def storeLow : Instr := ⟨.mov .q (.mem { base := some .rsi }) (.reg .rcx), 3⟩
def shiftRight : Instr := ⟨.shift .shr .q (.reg .rdx) (.imm8 32), 4⟩
def storeHigh : Instr := ⟨.mov .q (.mem { base := some .rsi, disp := 8 }) (.reg .rdx), 4⟩
def zero : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
def ret : Instr := ⟨.ret, 1⟩

def decode : List UInt8 → Option Instr
  | 0x48 :: 0x8b :: 0x17 :: _ => some load
  | 0x48 :: 0x89 :: 0xd1 :: _ => some copyReg
  | 0x48 :: 0xc1 :: 0xe1 :: 0x20 :: _ => some shiftLeft
  | 0x48 :: 0x89 :: 0x0e :: _ => some storeLow
  | 0x48 :: 0xc1 :: 0xea :: 0x20 :: _ => some shiftRight
  | 0x48 :: 0x89 :: 0x56 :: 0x08 :: _ => some storeHigh
  | 0x31 :: 0xc0 :: _ => some zero
  | 0xc3 :: _ => some ret
  | _ => none

def instructions : List Instr := [load, copyReg, shiftLeft, storeLow, shiftRight, storeHigh, zero, ret]

def offsets : List Nat := [0, 3, 6, 10, 13, 17, 21, 23]

theorem image_decode :
    offsets.map (fun offset => decode (image.drop offset)) = instructions.map some := by
  decide +kernel


/-- The candidate image must be present in memory at the function's entry. -/
def memoryImage (base : Val) (mem : Mem) : List UInt8 :=
  (List.range image.length).map fun i => UInt8.ofBitVec (mem.read (base + BitVec.ofNat 64 i))

def ImageLoaded (base : Val) (mem : Mem) : Prop := memoryImage base mem = image

def fetch (base : Val) (s : Cpu) : Option Instr :=
  let offset := (s.rip - base).toNat
  if offset ∈ offsets then decode ((memoryImage base s.mem).drop offset) else none

theorem encoded_extents :
    (offsets.zip instructions).map (fun site => site.1 + site.2.len) =
      offsets.drop 1 ++ [image.length] := by decide +kernel

theorem fetch_site (base : Val) (s : Cpu) (i : Nat) (endImage : i < offsets.length)
    (loaded : ImageLoaded base s.mem) (pc : s.rip = base + BitVec.ofNat 64 offsets[i]) :
    fetch base s = some instructions[i]! := by
  have inside : ∀ offset ∈ offsets, offset < 2^64 := by decide +kernel
  have member : offsets[i] ∈ offsets := List.getElem_mem endImage
  have byteOffset : (s.rip - base).toNat = offsets[i] := by
    rw [pc, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (inside _ member)]
  have decoded := congrArg (fun is : List (Option Instr) => is[i]?) image_decode
  have fit : i < instructions.length := endImage
  simp only [List.getElem?_map, List.getElem?_eq_getElem endImage, List.getElem?_eq_getElem fit,
    Option.map_some] at decoded
  unfold fetch
  rw [byteOffset, if_pos member, loaded]
  simpa [getElem!_pos, fit] using Option.some.inj decoded

inductive Retires (base : Val) : Cpu → List Observation → Cpu → Prop
  | done (s : Cpu) : Retires base s [] s
  | next {s final : Cpu} {i : Instr} {trace : List Observation} :
      s.ms = none → fetch base s = some i → Retires base (step i s) trace final →
      Retires base s (observe s i :: trace) final

inductive Replay (base stop : Val) : Cpu → List Observation → Cpu → Prop
  | done (s : Cpu) : s.rip = stop → Replay base stop s [] s
  | next {s final : Cpu} {i : Instr} {trace : List Observation} :
      s.ms = none → s.rip ≠ stop → fetch base s = some i → Replay base stop (step i s) trace final →
      Replay base stop s (observe s i :: trace) final

inductive Interleaves (base : Val) : Cpu → List Observation → Cpu → Prop
  | done (s : Cpu) : Interleaves base s [] s
  | cpu {s final : Cpu} {i : Instr} {trace : List Observation} :
      s.ms = none → fetch base s = some i → Interleaves base (step i s) trace final →
      Interleaves base s (observe s i :: trace) final
  | peer {s final : Cpu} {trace : List Observation} (a : Val) (b : BitVec 8) :
      Interleaves base {s with mem := s.mem.write a b} trace final → Interleaves base s trace final

def trace (base : Val) (s : Cpu) : List Observation :=
  [⟨base, 3, some (s.regs.rdi, 8), none⟩, ⟨base + 3, 3, none, none⟩,
   ⟨base + 6, 4, none, none⟩, ⟨base + 10, 3, none, some (s.regs.rsi, 8)⟩,
   ⟨base + 13, 4, none, none⟩, ⟨base + 17, 4, none, some (s.regs.rsi + 8, 8)⟩,
   ⟨base + 21, 2, none, none⟩, ⟨base + 23, 1, some (s.regs.rsp, 8), none⟩]

def counter (s : Cpu) : Val := s.mem.readSize .q s.regs.rdi

def writeOutput (s : Cpu) : Mem :=
  (s.mem.writeSize .q s.regs.rsi (lowWord (counter s))).writeSize .q (s.regs.rsi + 8) (highWord (counter s))

end Libp2p.NoiseNonce.X86_64
