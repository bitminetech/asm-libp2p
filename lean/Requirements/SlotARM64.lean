import Models.SlotARM64
import Models.VarintLengthARM64

namespace Libp2p.Slot.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (patchState)

abbrev Val := BitVec 64

def InBytes (address start : Val) (width : Nat) : Prop :=
  ∃ i : Fin width, address = start + BitVec.ofNat 64 i.val

def handle (s : State) : Val := s.mem.read64 (s.readReg64 x2)

def headerAt (s : State) (offset : Val) : Val :=
  s.mem.read64 (s.readReg64 .x0 + offset)

def header (s : State) (table : Table) := headerAt s (offsetWord table (handle s))

def result (s : State) (table : Table) : Val :=
  BitVec.ofNat 64 (lookup table (fun offset => headerAt s (BitVec.ofNat 64 offset)) (handle s))

def referenceMemory (s : State) (table : Table) : Memory :=
  s.mem.write64 (s.readReg64 x3) (result s table)

structure Entry (base : Val) (s : State) (extent : Nat) (table : Table) : Prop where
  valid : ValidTable extent table
  loaded : HasImage base s.mem
  running : s.status = .Running
  pc : s.pc = base
  stateAligned : (s.readReg64 .x0).toNat % 8 = 0
  descriptorAligned : (s.readReg64 .x1).toNat % 8 = 0
  handleAligned : (s.readReg64 x2).toNat % 8 = 0
  outputAligned : (s.readReg64 x3).toNat % 8 = 0
  stateRead : ∀ offset : Nat, offset + 8 ≤ extent →
    s.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 offset) 8 = true
  descriptor0 : s.mem.read64 (s.readReg64 .x1) = BitVec.ofNat 64 table.start
  descriptor1 : s.mem.read64 (s.readReg64 .x1 + 8) = countWord table
  descriptor2 : s.mem.read64 (s.readReg64 .x1 + 16) = BitVec.ofNat 64 table.kind.stride
  descriptorRead : ∀ word : Fin 3, s.mem.canRead (s.readReg64 .x1 + BitVec.ofNat 64 (8 * word.val)) 8 = true
  handleRead : s.mem.canRead (s.readReg64 x2) 8 = true
  outputWrite : s.mem.canWrite (s.readReg64 x3) 8 = true
  outputSeparate : ∀ a, InBytes a (s.readReg64 x3) 8 →
    ¬InBytes a (s.readReg64 .x0) extent ∧ ¬InBytes a (s.readReg64 .x1) 24 ∧ ¬InBytes a (s.readReg64 x2) 8
  codeSeparate : ∀ i : Fin 8, ∀ j : Fin 76,
    s.readReg64 x3 + BitVec.ofNat 64 i.val ≠ base + BitVec.ofNat 64 j.val
  returnOutside : ∀ i : Fin 19, s.readReg64 .lr ≠ base + BitVec.ofNat 64 (4 * i.val)
  stateExtent : (s.readReg64 .x0).toNat + extent ≤ 2^64
  descriptorExtent : (s.readReg64 .x1).toNat + 24 ≤ 2^64
  handleExtent : (s.readReg64 x2).toNat + 8 ≤ 2^64
  outputExtent : (s.readReg64 x3).toNat + 8 ≤ 2^64
  stackAligned : s.sp.toNat % 16 = 0

def beforeRange : List Nat := [0, 1, 2, 3, 4, 5]
def inRange : List Nat := [6, 7, 8, 9, 10, 11, 12]
def generationMatches : List Nat := [13, 14]
def epilogue : List Nat := [16, 17, 18]

def path (s : State) (table : Table) : List Nat :=
  beforeRange ++
    (if low32 (handle s) < countWord table then
      inRange ++
        (if low32 (header s table) = high32 (handle s) then
          generationMatches ++ (if high32 (header s table) = 0 then [] else [15])
        else [])
    else []) ++ epilogue

abbrev Access := Val × Option (Val × Nat × Bool)

def observation (s : State) (instr : Instr) : Access :=
  (s.pc, match instr with
    | .ldr _ width _ _ mode => some ((evalAddrMode s mode).1, width.bytes, false)
    | .str width _ mode => some ((evalAddrMode s mode).1, width.bytes, true)
    | _ => none)

def permitted (s : State) (instr : Instr) : Prop :=
  match instr with
  | .ldr _ width _ _ mode => s.mem.canRead (evalAddrMode s mode).1 width.bytes = true
  | .str width _ mode => s.mem.canWrite (evalAddrMode s mode).1 width.bytes = true
  | _ => True

def eventAt (base state descriptor input output offset : Val) (site : Nat) : Access :=
  (base + BitVec.ofNat 64 (4 * site), match site with
    | 0 => some (input, 8, false)
    | 2 => some (descriptor + 8, 8, false)
    | 6 => some (descriptor + 16, 8, false)
    | 7 => some (descriptor, 8, false)
    | 9 => some (state + offset, 8, false)
    | 16 => some (output, 8, true)
    | _ => none)

def trace (base : Val) (s : State) (table : Table) : List Access :=
  (path s table).map (eventAt base (s.readReg64 .x0) (s.readReg64 .x1)
    (s.readReg64 x2) (s.readReg64 x3) (offsetWord table (handle s)))

inductive ObservedStep (base : Val) : State → State → Access → Prop
  | exec {s : State} (index : Fin instructions.length)
      (running : s.status = .Running)
      (fetched : (program base).fetchMem s.mem s.pc = some instructions[index.val])
      (grant : permitted s instructions[index.val]) :
      ObservedStep base s ((program base).evalInst instructions[index.val] s)
        (observation s instructions[index.val])

inductive Retires (base : Val) : List Access → State → State → Prop
  | done (s : State) : Retires base [] s s
  | next {event trace initial after final} : ObservedStep base initial after event →
      Retires base trace after final → Retires base (event :: trace) initial final

inductive Interleaves (base : Val) : List Access → State → State → Prop
  | done (s : State) : Interleaves base [] s s
  | cpu {event trace initial after final} : ObservedStep base initial after event →
      Interleaves base trace after final → Interleaves base (event :: trace) initial final
  | peer {trace initial final} (address : Val) (byte : BitVec 8) :
      Interleaves base trace (patchState initial address byte) final →
      Interleaves base trace initial final

end Libp2p.Slot.ARM64
