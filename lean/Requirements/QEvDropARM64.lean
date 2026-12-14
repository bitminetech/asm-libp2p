import Models.QEvDropARM64
import Requirements.CopyARM64Equal
import Proofs.MplexHeader

namespace Libp2p.QEvDrop.ARM64

open Arm64
open MplexHeader (Span Disjoint)
open VarintLength.ARM64 (ambient applyStateWrites)
open Libp2p.Copy.ARM64 (DataAccess Event byteView)

def stateAddress (s : State) : Addr := s.readReg64 .x0
def inputAddress (s : State) : Addr := s.readReg64 .x1
def frame (s : State) : Addr := s.sp - 80
def slot (s : State) (offset : Nat) : Addr := frame s + BitVec.ofNat 64 offset
def partAddress (s : State) : Addr := stateAddress s + 24
def countAddress (s : State) : Addr := stateAddress s + 16
def resume (base : Addr) : Addr := site base 29

def sourceAddress (s : State) (records : Events) (accepted : Nat) : Addr :=
  partAddress s + BitVec.ofNat 64 (removed records accepted)

def retainedCount (records : Events) (accepted : Nat) : Nat :=
  byteCount (remaining records accepted)

def scanHeaders (mem : Memory) (part : Addr) (cursor : Nat) : Events → Prop
  | [] => True
  | record :: rest =>
    let position := part + BitVec.ofNat 64 cursor
    16 ≤ record.length ∧ mem.canRead position 8 = true ∧
      mem.read64 position = BitVec.ofNat 64 record.length ∧
      scanHeaders mem part (cursor + record.length) rest

structure Entry (base : Addr) (s : State) (records : Events) (accepted : Nat) : Prop where
  valid : accepts records
  acceptedFits : accepted < 2^64
  wrapper : HasImage base s.mem
  leaf : Copy.ARM64.ImageLoaded (callee base) s.mem
  running : s.status = .Running
  pc : s.pc = base
  stackAligned : s.sp.toNat % 16 = 0
  frameExtent : 80 ≤ s.sp.toNat
  stateAligned : (stateAddress s).toNat % 8 = 0
  inputAligned : (inputAddress s).toNat % 8 = 0
  stateExtent : (stateAddress s).toNat + (partOffset + capacity) < 2^64
  inputExtent : (inputAddress s).toNat + 8 ≤ 2^64
  readStack : ∀ offset, offset % 8 = 0 → offset + 8 ≤ 80 → s.mem.canRead (slot s offset) 8 = true
  writeStack : ∀ offset, offset % 8 = 0 → offset + 8 ≤ 80 → s.mem.canWrite (slot s offset) 8 = true
  inputReadable : s.mem.canRead (inputAddress s) 8 = true
  inputValue : s.mem.read64 (inputAddress s) = BitVec.ofNat 64 accepted
  sizeValue : s.mem.read64 (stateAddress s) = BitVec.ofNat 64 (partOffset + capacity)
  offsetValue : s.mem.read64 (stateAddress s + 8) = BitVec.ofNat 64 partOffset
  countValue : s.mem.read64 (countAddress s) = BitVec.ofNat 64 (byteCount records)
  countReadable : s.mem.canRead (countAddress s) 8 = true
  countWritable : s.mem.canWrite (countAddress s) 8 = true
  headers : scanHeaders s.mem (partAddress s) 0 records
  bytesMatch : ∀ i : Fin (encoded records).length,
    s.mem.read8 (partAddress s + BitVec.ofNat 64 i.val) = (encoded records)[i.val].toBitVec
  stateReadable : ∀ offset size, offset + size ≤ partOffset + capacity →
    s.mem.canRead (stateAddress s + BitVec.ofNat 64 offset) size = true
  stateWritable : ∀ offset size, offset + size ≤ partOffset + capacity →
    s.mem.canWrite (stateAddress s + BitVec.ofNat 64 offset) size = true
  stateFrame : Disjoint (stateAddress s) (partOffset + capacity) (frame s) 80
  inputFrame : Disjoint (inputAddress s) 8 (frame s) 80
  inputState : Disjoint (inputAddress s) 8 (stateAddress s) (partOffset + capacity)
  wrapperFrame : Disjoint base 124 (frame s) 80
  leafFrame : Disjoint (callee base) 184 (frame s) 80
  stateWrapper : Disjoint (stateAddress s) (partOffset + capacity) base 124
  stateLeaf : Disjoint (stateAddress s) (partOffset + capacity) (callee base) 184
  inputWrapper : Disjoint (inputAddress s) 8 base 124
  inputLeaf : Disjoint (inputAddress s) 8 (callee base) 184
  imagesApart : Disjoint base 124 (callee base) 184
  returnOutside : ¬ Span base 124 (s.readReg64 .lr) ∧
    ¬ Span (callee base) 184 (s.readReg64 .lr)

def observed (s : State) (op : Instr) : Event :=
  (s.pc, match op with
    | .stp .W64 _ _ mode =>
      let address := (evalAddrMode s mode).1
      [⟨address, 8, true⟩, ⟨address + 8, 8, true⟩]
    | .ldp .W64 _ _ _ mode =>
      let address := (evalAddrMode s mode).1
      [⟨address, 8, false⟩, ⟨address + 8, 8, false⟩]
    | .ldr _ width _ _ mode => [⟨(evalAddrMode s mode).1, width.bytes, false⟩]
    | .str width _ mode => [⟨(evalAddrMode s mode).1, width.bytes, true⟩]
    | _ => [])

def granted (s : State) (op : Instr) : Prop :=
  (∀ access ∈ (observed s op).2,
    (if access.write then s.mem.canWrite access.address access.count
     else s.mem.canRead access.address access.count) = true) ∧
  (match op with
  | .stp .W64 _ _ mode | .ldp .W64 _ _ _ mode | .ldr _ _ _ _ mode | .str _ _ mode =>
    mode.baseReg = .sp → s.spAligned = true
  | _ => True)

inductive Step (base : Addr) : State → State → Event → Prop
  | caller {s : State} (i : Fin 31)
      (running : s.status = .Running)
      (pc : s.pc = site base i.val)
      (fetched : (program base).fetchMem s.mem s.pc = some instructions[i.val]!)
      (grant : granted s instructions[i.val]!) :
      Step base s ((program base).evalInst instructions[i.val]! s) (observed s instructions[i.val]!)
  | copy (bound : Span (callee base) 184 event.1)
      (actual : Copy.ARM64.Observed (callee base) [event] s t) : Step base s t event

inductive Retires (base : Addr) : List Event → State → State → Prop
  | done : Retires base [] s s
  | next : Step base s t event → Retires base tail t u → Retires base (event :: tail) s u

abbrev PeerWrite := Addr × BitVec 8

inductive Interleaves (base : Addr) : State → List Event → List (List PeerWrite) → State → Prop
  | done (s : State) (tail : List PeerWrite) : Interleaves base s [] [tail] (applyStateWrites s tail)
  | cpu {s after final : State} {event : Event} {trace : List Event}
      {batch : List PeerWrite} {slots : List (List PeerWrite)} :
      Step base (applyStateWrites s batch) after event →
      Interleaves base after trace slots final →
      Interleaves base s (event :: trace) (batch :: slots) final

def setupTrace (base : Addr) (s : State) : List Event :=
  (List.range 6).map fun i =>
    (site base i, match i with
    | 0 => [⟨slot s 0, 8, true⟩, ⟨slot s 8, 8, true⟩]
    | 2 => [⟨inputAddress s, 8, false⟩]
    | 3 => [⟨countAddress s, 8, false⟩]
    | _ => [])

def scanTrace (base part : Addr) (cursor : Nat) (records : Events) (accepted : Nat) : List Event :=
  match records, accepted with
  | _, 0 => [(site base 6, [])]
  | [], _ + 1 => [(site base 6, []), (site base 7, []), (site base 8, [])]
  | record :: rest, n + 1 =>
    ((List.range 7).map fun i => (site base (i + 6),
      if i = 3 then [⟨part + BitVec.ofNat 64 cursor, 8, false⟩] else [])) ++
      scanTrace base part (cursor + record.length) rest n

def prepareTrace (base : Addr) (s : State) : List Event :=
  (List.range 16).map fun offset =>
    let i := offset + 13
    (site base i, match i with
    | 14 => [⟨countAddress s, 8, true⟩]
    | 18 => [⟨slot s 16, 8, true⟩, ⟨slot s 24, 8, true⟩]
    | 23 => [⟨slot s 32, 8, true⟩, ⟨slot s 40, 8, true⟩]
    | 25 => [⟨slot s 48, 8, true⟩, ⟨slot s 56, 8, true⟩]
    | _ => [])

def wordJob (records : Events) (accepted : Nat) : Copy.WordJob :=
  let data := copyJob records accepted
  ⟨BitVec.ofNat 64 data.mode, BitVec.ofNat 64 data.sourceExtent, BitVec.ofNat 64 data.stateExtent,
   BitVec.ofNat 64 data.sourceOffset, BitVec.ofNat 64 data.destinationOffset, BitVec.ofNat 64 data.count⟩

def copyTrace (base : Addr) (s : State) (records : Events) (accepted : Nat) : List Event :=
  Copy.ARM64.validationEvents (callee base) (slot s 16) (wordJob records accepted) ++
    Copy.ARM64.outcomeEvents (callee base)
      (0, some (sourceAddress s records accepted, partAddress s, BitVec.ofNat 64 (retainedCount records accepted)))

def returnTrace (base : Addr) (s : State) : List Event :=
  [(site base 29, [⟨slot s 0, 8, false⟩, ⟨slot s 8, 8, false⟩]), (site base 30, [])]

def trace (base : Addr) (s : State) (records : Events) (accepted : Nat) : List Event :=
  setupTrace base s ++ scanTrace base (partAddress s) 0 records accepted ++ prepareTrace base s ++
    copyTrace base s records accepted ++ returnTrace base s

def referenceMatch (s t : State) (records : Events) (accepted : Nat) : Prop :=
  t.readReg64 .x0 = 0 ∧
    ∀ address < 2^64, ¬ Span (frame s) 80 (BitVec.ofNat 64 address) →
      byteView t.mem address = resultMemory (byteView s.mem) (stateAddress s).toNat records accepted address

def ABI (s t : State) : Prop :=
  s.sp = t.sp ∧ t.pc = s.readReg64 .lr ∧ t.status = s.status ∧
    ∀ i : BitVec 5, 19 ≤ i.toNat → t.readReg64 (.gpr i) = s.readReg64 (.gpr i)

def accessAllowed (s : State) (records : Events) (accepted : Nat) (access : DataAccess) : Prop :=
  ∀ i : Fin access.count,
    let address := access.address + BitVec.ofNat 64 i.val
    Span (frame s) 80 address ∨
      if access.write then
        Span (countAddress s) 8 address ∨ Span (partAddress s) (retainedCount records accepted) address
      else
        Span (inputAddress s) 8 address ∨ Span (stateAddress s) (partOffset + capacity) address

end Libp2p.QEvDrop.ARM64
