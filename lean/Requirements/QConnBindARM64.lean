import Models.QConnBindARM64
import Models.VarintLengthARM64

namespace Libp2p.QConnBind.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (patchState)

abbrev Addr := BitVec 64

def inputAddr (s : State) (offset : Nat) : Addr :=
  s.readReg64 x1 + BitVec.ofNat 64 offset

def stateAddr (s : State) (offset : Nat) : Addr :=
  s.readReg64 .x0 + BitVec.ofNat 64 offset

def handleAddr (s : State) (b : Binding) : Addr :=
  stateAddr s (handleOffset b.geometry b.index)

def mapAddr (s : State) (b : Binding) : Addr :=
  stateAddr s (mapOffset b.map b.handle)

def SpanApart (p : Addr) (n : Nat) (q : Addr) (m : Nat) : Prop :=
  ∀ i : Fin n, ∀ j : Fin m, p + BitVec.ofNat 64 i.val ≠ q + BitVec.ofNat 64 j.val

structure Entry (base : Addr) (s : State) (b : Binding) : Prop where
  loaded : HasImage base s.mem
  running : s.status = .Running
  pc : s.pc = base
  stateSpan : (s.readReg64 .x0).toNat + b.extent ≤ 2^64
  inputSpan : (s.readReg64 x1).toNat + bindingBytes ≤ 2^64
  stateAligned : (s.readReg64 .x0).toNat % wordAlignment = 0
  inputAligned : (s.readReg64 x1).toNat % wordAlignment = 0
  stackAligned : s.sp.toNat % 16 = 0
  returnOutside : ∀ i : Fin 19, s.readReg64 .lr ≠ base + BitVec.ofNat 64 (4 * i.val)
  inputSeparate : SpanApart (s.readReg64 .x0) b.extent (s.readReg64 x1) bindingBytes
  codeSeparate : SpanApart (s.readReg64 .x0) b.extent base (4 * words.length)
  handleReadable : s.mem.canRead (inputAddr s handleField) 8 = true
  slotReadable : s.mem.canRead (inputAddr s slotField) 8 = true
  countReadable : s.mem.canRead (stateAddr s Conn.stateCountField) 8 = true
  startReadable : s.mem.canRead (stateAddr s Conn.stateStartField) 8 = true
  mapReadable : s.mem.canRead (stateAddr s mapField) 8 = true
  handleWord : s.mem.read64 (inputAddr s handleField) = b.handle
  slotWord : s.mem.read64 (inputAddr s slotField) = BitVec.ofNat 64 b.slot
  countWord : s.mem.read64 (stateAddr s Conn.stateCountField) = BitVec.ofNat 64 b.geometry.count
  startWord : s.mem.read64 (stateAddr s Conn.stateStartField) = BitVec.ofNat 64 b.geometry.start
  mapWord : s.mem.read64 (stateAddr s mapField) = BitVec.ofNat 64 b.map
  handleWritable : s.mem.canWrite (handleAddr s b) 8 = true
  mapWritable : b.key < b.geometry.count → s.mem.canWrite (mapAddr s b) 4 = true

def referenceMemory (s : State) (b : Binding) : Memory :=
  let updated := s.mem.write64 (handleAddr s b) b.handle
  match mapUpdate b.geometry b.map b.index b.handle with
  | none => updated
  | some (offset, index) => updated.write32 (stateAddr s offset) index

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

def eventAt (base : Addr) (s : State) (b : Binding) (site : Nat) : Access :=
  (base + BitVec.ofNat 64 (4 * site), match site with
    | 0 => some (false, inputAddr s handleField, 8)
    | 1 => some (false, inputAddr s slotField, 8)
    | 3 => some (true, handleAddr s b, 8)
    | 5 => some (false, stateAddr s Conn.stateCountField, 8)
    | 8 => some (false, stateAddr s Conn.stateStartField, 8)
    | 14 => some (false, stateAddr s mapField, 8)
    | 16 => some (true, mapAddr s b, 4)
    | _ => none)

def path (b : Binding) : List Nat :=
  List.range 8 ++ (if b.writesMap then List.range' 8 9 else []) ++ [17, 18]

def callTrace (base : Addr) (s : State) (b : Binding) : List Access :=
  (path b).map (eventAt base s b)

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

end Libp2p.QConnBind.ARM64
