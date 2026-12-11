import Models.HandleARM64
import Models.VarintLengthARM64

namespace Libp2p.Handle.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (patchState)

abbrev Val := BitVec 64

def InBytes (address start : Val) (width : Nat) : Prop :=
  ∃ i : Fin width, address = start + BitVec.ofNat 64 i.val

open Libp2p.Slot (recordOffset)

def offset (pick : Selection extent) : Val :=
  BitVec.ofNat 64 (recordOffset pick.table pick.index)

def header (s : State) (pick : Selection extent) : Val :=
  s.mem.read64 (s.readReg64 .x0 + offset pick)

def result (s : State) (pick : Selection extent) : Val :=
  expected pick ((header s pick).setWidth 32)

def referenceMemory (s : State) (pick : Selection extent) : Memory :=
  s.mem.write64 (s.readReg64 x2) (result s pick)

structure Entry (base : Val) (s : State) (extent : Nat) (pick : Selection extent) : Prop where
  loaded : HasImage base s.mem
  running : s.status = .Running
  pc : s.pc = base
  stateAligned : (s.readReg64 .x0).toNat % 8 = 0
  descriptorAligned : (s.readReg64 .x1).toNat % 8 = 0
  outputAligned : (s.readReg64 x2).toNat % 8 = 0
  stateRead : ∀ atOffset : Nat, atOffset + 8 ≤ extent →
    s.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 atOffset) 8 = true
  descriptor0 : s.mem.read64 (s.readReg64 .x1) = offset pick
  descriptor1 : s.mem.read64 (s.readReg64 .x1 + 8) = BitVec.ofNat 64 pick.table.start
  descriptor2 : s.mem.read64 (s.readReg64 .x1 + 16) = BitVec.ofNat 64 (scale pick.table.kind)
  descriptorRead : ∀ word : Fin 3, s.mem.canRead (s.readReg64 .x1 + BitVec.ofNat 64 (8 * word.val)) 8 = true
  outputWrite : s.mem.canWrite (s.readReg64 x2) 8 = true
  outputSeparate : ∀ a, InBytes a (s.readReg64 x2) 8 →
    ¬InBytes a (s.readReg64 .x0) extent ∧ ¬InBytes a (s.readReg64 .x1) 24
  codeSeparate : ∀ i : Fin 8, ∀ j : Fin 44,
    s.readReg64 x2 + BitVec.ofNat 64 i.val ≠ base + BitVec.ofNat 64 j.val
  returnOutside : ∀ i : Fin 11, s.readReg64 .lr ≠ base + BitVec.ofNat 64 (4 * i.val)
  stateExtent : (s.readReg64 .x0).toNat + extent ≤ 2^64
  descriptorExtent : (s.readReg64 .x1).toNat + 24 ≤ 2^64
  outputExtent : (s.readReg64 x2).toNat + 8 ≤ 2^64
  stackAligned : s.sp.toNat % 16 = 0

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

def eventAt (base state descriptor output slotOffset : Val) (site : Nat) : Access :=
  (base + BitVec.ofNat 64 (4 * site), match site with
    | 0 => some (descriptor, 8, false)
    | 1 => some (descriptor + 8, 8, false)
    | 3 => some (descriptor + 16, 8, false)
    | 6 => some (state + slotOffset, 8, false)
    | 8 => some (output, 8, true)
    | _ => none)

def trace (base : Val) (s : State) (pick : Selection extent) : List Access :=
  (List.range 11).map (eventAt base (s.readReg64 .x0) (s.readReg64 .x1)
    (s.readReg64 x2) (offset pick))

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

end Libp2p.Handle.ARM64
