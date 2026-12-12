import Models.QEventARM64
import Models.VarintLengthARM64

namespace Libp2p.QEvent.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (patchState)

abbrev Addr := BitVec 64

def inputAddr (s : State) : Addr := s.readReg64 x1
def outputAddr (s : State) : Addr := s.readReg64 x2

def stateAddr (s : State) (offset : Nat) : Addr :=
  s.readReg64 .x0 + BitVec.ofNat 64 offset

def SpanApart (p : Addr) (n : Nat) (q : Addr) (m : Nat) : Prop :=
  ∀ i : Fin n, ∀ j : Fin m, p + BitVec.ofNat 64 i.val ≠ q + BitVec.ofNat 64 j.val

def appendAddress (s : State) (q : Reservation) : Addr := stateAddr s q.offset

def Footprint (s : State) (q : Reservation) (p : Addr) : Prop :=
  ∃ i < q.header.size.toNat, p = stateAddr s i

structure Entry (base : Addr) (s : State) (q : Reservation) : Prop where
  layout : q.Layout
  loaded : HasImage base s.mem
  running : s.status = .Running
  pc : s.pc = base
  stateSpan : (s.readReg64 .x0).toNat + q.header.size.toNat ≤ 2^64
  inputSpan : (inputAddr s).toNat + 16 ≤ 2^64
  outputSpan : (outputAddr s).toNat + 8 ≤ 2^64
  stateAligned : (s.readReg64 .x0).toNat % 8 = 0
  inputAligned : (inputAddr s).toNat % 8 = 0
  outputAligned : (outputAddr s).toNat % 8 = 0
  stackAligned : s.sp.toNat % 16 = 0
  returnOutside : ∀ i : Fin 21, s.readReg64 .lr ≠ base + BitVec.ofNat 64 (4 * i.val)
  stateCode : SpanApart (s.readReg64 .x0) q.header.size.toNat base (4 * words.length)
  stateInput : SpanApart (s.readReg64 .x0) q.header.size.toNat (inputAddr s) 16
  outputState : SpanApart (outputAddr s) 8 (s.readReg64 .x0) q.header.size.toNat
  outputInput : SpanApart (outputAddr s) 8 (inputAddr s) 16
  outputCode : SpanApart (outputAddr s) 8 base (4 * words.length)
  kindReadable : s.mem.canRead (inputAddr s) 8 = true
  requestReadable : s.mem.canRead (inputAddr s + 8) 8 = true
  sizeReadable : s.mem.canRead (stateAddr s 0) 8 = true
  countReadable : s.mem.canRead (stateAddr s 16) 8 = true
  kindWord : s.mem.read64 (inputAddr s) = q.request.kind
  requestWord : s.mem.read64 (inputAddr s + 8) = q.request.size
  sizeWord : s.mem.read64 (stateAddr s 0) = q.header.size
  countWord : s.mem.read64 (stateAddr s 16) = q.header.count
  countWritable : q.enough → s.mem.canWrite (stateAddr s 16) 8 = true
  headerSizeWritable : q.enough → s.mem.canWrite (appendAddress s q) 8 = true
  headerKindWritable : q.enough → s.mem.canWrite (stateAddr s (q.offset + 8)) 8 = true
  lastWritable : q.enough → s.mem.canWrite (stateAddr s q.last) 8 = true
  outputWritable : q.enough → s.mem.canWrite (outputAddr s) 8 = true

def applyChange (m : Memory) (s : State) (q : Reservation) (c : Change) : Memory :=
  let count := m.write64 (stateAddr s 16) (BitVec.ofNat 64 c.newCount)
  let last := count.write64 (stateAddr s q.last) 0
  let sized := last.write64 (stateAddr s c.offset) c.size
  let tagged := sized.write64 (stateAddr s (c.offset + 8)) c.kind
  tagged.write64 (outputAddr s) (BitVec.ofNat 64 c.offset)

def referenceMemory (s : State) (q : Reservation) : Memory :=
  match reference q with
  | none => s.mem
  | some change => applyChange s.mem s q change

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

def eventAt (base : Addr) (s : State) (q : Reservation) (site : Nat) : Access :=
  (base + BitVec.ofNat 64 (4 * site), match site with
    | 0 => some (false, inputAddr s, 8)
    | 1 => some (false, inputAddr s + 8, 8)
    | 2 => some (false, stateAddr s 0, 8)
    | 3 => some (false, stateAddr s 16, 8)
    | 11 => some (true, stateAddr s 16, 8)
    | 13 => some (true, stateAddr s q.last, 8)
    | 14 => some (true, appendAddress s q, 8)
    | 15 => some (true, stateAddr s (q.offset + 8), 8)
    | 16 => some (true, outputAddr s, 8)
    | _ => none)

def path (q : Reservation) : List Nat :=
  List.range 8 ++ (if q.enough then (List.range 11).map (· + 8) else [19, 20])

def callTrace (base : Addr) (s : State) (q : Reservation) : List Access :=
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

end Libp2p.QEvent.ARM64
