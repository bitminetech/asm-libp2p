import Models.QStreamOfARM64
import Models.VarintLengthARM64

namespace Libp2p.QStreamOf.ARM64
open Arm64
open QStreamBind (stateStartField stateCountField mapField)
open Libp2p.VarintLength.ARM64 (patchState)

abbrev Addr := BitVec 64

def inputAddr (s : State) : Addr := s.readReg64 x1
def outputAddr (s : State) : Addr := s.readReg64 x2

def stateAddr (s : State) (offset : Nat) : Addr :=
  s.readReg64 .x0 + BitVec.ofNat 64 offset

def SpanApart (p : Addr) (n : Nat) (q : Addr) (m : Nat) : Prop :=
  ∀ i : Fin n, ∀ j : Fin m, p + BitVec.ofNat 64 i.val ≠ q + BitVec.ofNat 64 j.val

structure Entry (base : Addr) (s : State) (q : Lookup) : Prop where
  loaded : HasImage base s.mem
  running : s.status = .Running
  pc : s.pc = base
  stateSpan : (s.readReg64 .x0).toNat + q.extent ≤ 2^64
  inputSpan : (inputAddr s).toNat + 8 ≤ 2^64
  outputSpan : (outputAddr s).toNat + 8 ≤ 2^64
  stateAligned : (s.readReg64 .x0).toNat % 8 = 0
  inputAligned : (inputAddr s).toNat % 8 = 0
  outputAligned : (outputAddr s).toNat % 8 = 0
  stackAligned : s.sp.toNat % 16 = 0
  returnOutside : ∀ i : Fin 23, s.readReg64 .lr ≠ base + BitVec.ofNat 64 (4 * i.val)
  outputState : SpanApart (outputAddr s) 8 (s.readReg64 .x0) q.extent
  outputInput : SpanApart (outputAddr s) 8 (inputAddr s) 8
  outputCode : SpanApart (outputAddr s) 8 base (4 * words.length)
  inputReadable : s.mem.canRead (inputAddr s) 8 = true
  countReadable : s.mem.canRead (stateAddr s stateCountField) 8 = true
  startReadable : s.mem.canRead (stateAddr s stateStartField) 8 = true
  mapReadable : s.mem.canRead (stateAddr s mapField) 8 = true
  indexReadable : q.key < q.geometry.count → s.mem.canRead (stateAddr s q.mapWord) 4 = true
  liveReadable : q.index.toNat < q.geometry.count → s.mem.canRead (stateAddr s (q.slot + liveField)) 4 = true
  idReadable : q.index.toNat < q.geometry.count → q.live ≠ 0 → s.mem.canRead (stateAddr s (q.slot + idField)) 8 = true
  handleWord : s.mem.read64 (inputAddr s) = q.handle
  countWord : s.mem.read64 (stateAddr s stateCountField) = BitVec.ofNat 64 q.geometry.count
  startWord : s.mem.read64 (stateAddr s stateStartField) = BitVec.ofNat 64 q.geometry.start
  mapWord : s.mem.read64 (stateAddr s mapField) = BitVec.ofNat 64 q.map
  indexWord : q.key < q.geometry.count → s.mem.read32 (stateAddr s q.mapWord) = q.index
  liveWord : q.index.toNat < q.geometry.count → s.mem.read32 (stateAddr s (q.slot + liveField)) = q.live
  idWord : q.index.toNat < q.geometry.count → q.live ≠ 0 → s.mem.read64 (stateAddr s (q.slot + idField)) = q.id
  outputWritable : s.mem.canWrite (outputAddr s) 8 = true

def referenceMemory (s : State) (q : Lookup) : Memory :=
  s.mem.write64 (outputAddr s) (BitVec.ofNat 64 q.result)

abbrev Access := Addr × Option (Bool × Addr × Nat)

def observe (s : State) (i : Instr) : Access :=
  (s.pc, match i with
    | .ldr _ w _ _ mode => some (false, (evalAddrMode s mode).1, w.bytes)
    | .str w _ mode => some (true, (evalAddrMode s mode).1, w.bytes)
    | _ => none)

def accessGranted (s : State) (i : Instr) : Prop :=
  match i with
  | .ldr _ w _ _ mode => s.mem.canRead (evalAddrMode s mode).1 w.bytes = true
  | .str w _ mode => s.mem.canWrite (evalAddrMode s mode).1 w.bytes = true
  | _ => True

def eventAt (base : Addr) (s : State) (q : Lookup) (site : Nat) : Access :=
  (base + BitVec.ofNat 64 (4 * site), match site with
    | 0 => some (false, inputAddr s, 8)
    | 2 => some (false, stateAddr s stateCountField, 8)
    | 5 => some (false, stateAddr s mapField, 8)
    | 7 => some (false, stateAddr s q.mapWord, 4)
    | 10 => some (false, stateAddr s stateStartField, 8)
    | 14 => some (false, stateAddr s (q.slot + liveField), 4)
    | 16 => some (false, stateAddr s (q.slot + idField), 8)
    | 20 => some (true, outputAddr s, 8)
    | _ => none)

def path (q : Lookup) : List Nat :=
  [0, 1, 2, 3, 4] ++
  (if q.key < q.geometry.count then
    [5, 6, 7, 8, 9] ++
    (if q.index.toNat < q.geometry.count then
      [10, 11, 12, 13, 14, 15] ++
      (if q.live ≠ 0 then [16, 17, 18] ++ (if q.id = q.handle then [] else [19])
       else [19])
    else [19])
  else [19]) ++ [20, 21, 22]

def callTrace (base : Addr) (s : State) (q : Lookup) : List Access :=
  (path q).map (eventAt base s q)

inductive ObservedStep (p : Program) : State → State → Access → Prop
  | exec {s : State} {i : Instr} (running : s.status = .Running)
      (fetched : p.fetchMem s.mem s.pc = some i) (leaf : i ∈ instructions)
      (grant : accessGranted s i) : ObservedStep p s (p.evalInst i s) (observe s i)

inductive Retires (p : Program) : List Access → State → State → Prop
  | done (s : State) : Retires p [] s s
  | next {event trace initial after final} : ObservedStep p initial after event →
      Retires p trace after final → Retires p (event :: trace) initial final

inductive Interleaves (p : Program) : List Access → State → State → Prop
  | done (s : State) : Interleaves p [] s s
  | cpu {event trace initial after final} : ObservedStep p initial after event →
      Interleaves p trace after final → Interleaves p (event :: trace) initial final
  | peer {trace initial final} (address : Addr) (byte : BitVec 8)
      (code : ∀ event ∈ trace, ∀ i : Fin 4, event.1 + BitVec.ofNat 64 i.val ≠ address)
      (data : ∀ event ∈ trace, ∀ write p n, event.2 = some (write, p, n) →
        ∀ i : Fin n, p + BitVec.ofNat 64 i.val ≠ address) :
      Interleaves p trace (patchState initial address byte) final →
      Interleaves p trace initial final

end Libp2p.QStreamOf.ARM64
