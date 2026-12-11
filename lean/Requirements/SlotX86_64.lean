import Models.SlotX86_64
import Models.YamuxHeaderX86_64Trace

namespace Libp2p.Slot.X86_64
open X86

def handle (s : Cpu) : Val := s.mem.readSize .q s.regs.rdx
def headerAt (s : Cpu) (offset : Val) : Val := s.mem.readSize .q (s.regs.rdi + offset)
def header (s : Cpu) (table : Table) : Val := headerAt s (offsetWord table (handle s))

def result (s : Cpu) (table : Table) : Val :=
  BitVec.ofNat 64 (lookup table (fun off => headerAt s (BitVec.ofNat 64 off)) (handle s))

def referenceMemory (s : Cpu) (table : Table) : Mem := s.mem.writeSize .q s.regs.rcx (result s table)

def InBytes (address start : Val) (width : Nat) : Prop :=
  ∃ i : Fin width, address = start + BitVec.ofNat 64 i.val

structure Entry (base : Val) (s : Cpu) (extent : Nat) (table : Table) : Prop where
  valid : ValidTable extent table
  loaded : ImageLoaded base s.mem
  running : s.ms = none
  pc : s.rip = base
  stateAligned : s.regs.rdi.toNat % 8 = 0
  descriptorAligned : s.regs.rsi.toNat % 8 = 0
  handleAligned : s.regs.rdx.toNat % 8 = 0
  outputAligned : s.regs.rcx.toNat % 8 = 0
  stateReadable : ∀ i : Fin extent, canonical (s.regs.rdi + BitVec.ofNat 64 i.val) = true
  descriptorReadable : ∀ i : Fin 24, canonical (s.regs.rsi + BitVec.ofNat 64 i.val) = true
  handleReadable : ∀ i : Fin 8, canonical (s.regs.rdx + BitVec.ofNat 64 i.val) = true
  outputWritable : ∀ i : Fin 8, canonical (s.regs.rcx + BitVec.ofNat 64 i.val) = true
  stackReadable : ∀ i : Fin 8, canonical (s.regs.rsp + BitVec.ofNat 64 i.val) = true
  stateExtent : s.regs.rdi.toNat + extent ≤ 2^64
  descriptorExtent : s.regs.rsi.toNat + 24 ≤ 2^64
  handleExtent : s.regs.rdx.toNat + 8 ≤ 2^64
  outputExtent : s.regs.rcx.toNat + 8 ≤ 2^64
  stackAligned : s.regs.rsp.toNat % 16 = 8
  descriptor0 : s.mem.readSize .q s.regs.rsi = BitVec.ofNat 64 table.start
  descriptor1 : s.mem.readSize .q (s.regs.rsi + 8) = countWord table
  descriptor2 : s.mem.readSize .q (s.regs.rsi + 16) = BitVec.ofNat 64 table.kind.stride
  outputSeparate : ∀ a, InBytes a s.regs.rcx 8 →
    ¬InBytes a s.regs.rdi extent ∧ ¬InBytes a s.regs.rsi 24 ∧ ¬InBytes a s.regs.rdx 8
  stackSeparate : ∀ i j : Fin 8,
    s.regs.rcx + BitVec.ofNat 64 i.val ≠ s.regs.rsp + BitVec.ofNat 64 j.val
  codeSeparate : ∀ i : Fin 8, ∀ j : Fin image.length,
    s.regs.rcx + BitVec.ofNat 64 i.val ≠ base + BitVec.ofNat 64 j.val
  skipCanonical : canonical (base + 44) = true
  returnCanonical : canonical (s.mem.readSize .q s.regs.rsp) = true
  returnOutside : ∀ off ∈ offsets, s.mem.readSize .q s.regs.rsp ≠ base + BitVec.ofNat 64 off

abbrev Event := Val × List (Bool × Val × Nat)

def observation (s : Cpu) (inst : Instr) : Event :=
  let nextPC := s.rip + BitVec.ofNat 64 inst.len
  (s.rip, match inst.op with
    | .bin _ size _ src | .imulr size _ src _ =>
      YamuxHeader.X86_64.operandAccess false size s nextPC src
    | _ => YamuxHeader.X86_64.candidateDataAccess inst s)

def expect (base : Val) (s : Cpu) (table : Table) (site : Nat) : Event :=
  (base + BitVec.ofNat 64 offsets[site]!, match site with
    | 0 => [(false, s.regs.rdx, 8)]
    | 3 => [(false, s.regs.rsi + 8, 8)]
    | 5 => [(false, s.regs.rsi + 16, 8)]
    | 6 => [(false, s.regs.rsi, 8)]
    | 7 => [(false, s.regs.rdi + offsetWord table (handle s), 8)]
    | 14 => [(true, s.regs.rcx, 8)]
    | 16 => [(false, s.regs.rsp, 8)]
    | _ => [])

def beforeRange : List Nat := [0, 1, 2, 3, 4]
def matched : List Nat := [11, 12]
def indexed : List Nat := [5, 6, 7, 8, 9, 10]
def epilogue : List Nat := [14, 15, 16]

def path (s : Cpu) (table : Table) : List Nat :=
  beforeRange ++ (if low32 (handle s) < countWord table then
    indexed ++ (if low32 (header s table) = high32 (handle s) then
      matched ++ (if high32 (header s table) = 0 then [] else [13]) else []) else []) ++ epilogue

def trace (base : Val) (s : Cpu) (table : Table) : List Event :=
  (path s table).map (expect base s table)

inductive ObservedStep (base : Val) : Cpu → Cpu → Event → Prop
  | exec {s : Cpu} (i : Fin instructions.length) (running : s.ms = none)
      (fetched : fetch base s = some instructions[i.val]) :
      ObservedStep base s (step instructions[i.val] s) (observation s instructions[i.val])

inductive Retires (base : Val) : List Event → Cpu → Cpu → Prop
  | done (s : Cpu) : Retires base [] s s
  | next {event trace s t final} : ObservedStep base s t event →
      Retires base trace t final → Retires base (event :: trace) s final

inductive Interleaves (base : Val) : List Event → Cpu → Cpu → Prop
  | done (s : Cpu) : Interleaves base [] s s
  | cpu {event trace s t final} : ObservedStep base s t event →
      Interleaves base trace t final → Interleaves base (event :: trace) s final
  | peer {trace s final} (address : Val) (byte : BitVec 8) :
      Interleaves base trace {s with mem := s.mem.write address byte} final →
      Interleaves base trace s final

end Libp2p.Slot.X86_64
