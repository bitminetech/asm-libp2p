import Models.QCloseARM64
import Requirements.QEventARM64Equal
import Proofs.MplexHeader

namespace Libp2p.QClose.ARM64

open Arm64
open MplexHeader (Span Disjoint)
open QEvent.ARM64 (x1 x2)
open VarintLength.ARM64 (applyStateWrites)

abbrev Access := Addr × List (Addr × Nat × Bool)

def frame (s : State) : Addr := s.sp - 64

def slot (s : State) (i : Nat) : Addr := frame s + BitVec.ofNat 64 (8 * i)

def events (s : State) : Addr := s.readReg64 .x0

def inputAddress (s : State) : Addr := s.readReg64 x1

def queueWord (s : State) (off : Nat) : Addr := events s + BitVec.ofNat 64 off

structure Entry (base : Addr) (s : State) (q : Input) : Prop where
  queueLayout : QRoom.EventListCapacity q.header
  wrapper : HasImage base s.mem
  leaf : QEvent.ARM64.HasImage (callee base) s.mem
  running : s.status = .Running
  pc : s.pc = base
  stackAligned : s.sp.toNat % 16 = 0
  frameExtent : 64 ≤ s.sp.toNat
  stateAligned : (events s).toNat % 8 = 0
  inputAligned : (inputAddress s).toNat % 8 = 0
  stateExtent : (events s).toNat + q.header.size.toNat ≤ 2^64
  inputExtent : (inputAddress s).toNat + 8 ≤ 2^64
  stackReadable : ∀ i : Fin 7, s.mem.canRead (slot s i.val) 8 = true
  stackWritable : ∀ i : Fin 7, s.mem.canWrite (slot s i.val) 8 = true
  inputReadable : s.mem.canRead (inputAddress s) 8 = true
  sizeReadable : s.mem.canRead (queueWord s 0) 8 = true
  countReadable : s.mem.canRead (queueWord s 16) 8 = true
  inputWord : s.mem.read64 (inputAddress s) = q.connection
  sizeWord : s.mem.read64 (queueWord s 0) = q.header.size
  countWord : s.mem.read64 (queueWord s 16) = q.header.count
  countWritable : q.fits → s.mem.canWrite (queueWord s 16) 8 = true
  recordWritable : q.fits →
    ∀ i : Fin 4, s.mem.canWrite (queueWord s (QRoom.headerBytes + q.header.count.toNat + 8 * i.val)) 8 = true
  stateFrame : Disjoint (events s) q.header.size.toNat (frame s) 64
  inputFrame : Disjoint (inputAddress s) 8 (frame s) 64
  inputState : Disjoint (inputAddress s) 8 (events s) q.header.size.toNat
  wrapperFrame : Disjoint base 68 (frame s) 64
  leafFrame : Disjoint (callee base) 84 (frame s) 64
  stateWrapper : Disjoint (events s) q.header.size.toNat base 68
  stateLeaf : Disjoint (events s) q.header.size.toNat (callee base) 84
  returnOutside : ¬ Span base 68 (s.readReg64 .lr) ∧ ¬ Span (callee base) 84 (s.readReg64 .lr)

def observed (s : State) (i : Instr) : Access :=
  (s.pc, match i with
    | .stp .W64 _ _ mode =>
      let a := (evalAddrMode s mode).1
      [(a, 8, true), (a + 8, 8, true)]
    | .ldp .W64 _ _ _ mode =>
      let a := (evalAddrMode s mode).1
      [(a, 8, false), (a + 8, 8, false)]
    | .str width _ mode => [((evalAddrMode s mode).1, width.bytes, true)]
    | .ldr _ width _ _ mode => [((evalAddrMode s mode).1, width.bytes, false)]
    | _ => [])

def granted (s : State) (i : Instr) : Prop :=
  (∀ a n w, (a, n, w) ∈ (observed s i).2 →
    (if w then s.mem.canWrite a n else s.mem.canRead a n) = true) ∧
  (match i with
    | .stp .W64 _ _ mode | .ldp .W64 _ _ _ mode | .str _ _ mode | .ldr _ _ _ _ mode =>
      mode.baseReg = .sp → s.spAligned = true
    | _ => True)

def leafAccess (e : QEvent.ARM64.Access) : Access :=
  (e.1, e.2.toList.map fun (write, addr, width) => (addr, width, write))

inductive Step (base : Addr) : State → State → Access → Prop
  | caller {s : State} (i : Fin 17)
      (running : s.status = .Running)
      (pc : s.pc = site base i)
      (fetched : (program base).fetchMem s.mem s.pc = some instructions[i.val]!)
      (grant : granted s instructions[i.val]!) :
      Step base s ((program base).evalInst instructions[i.val]! s) (observed s instructions[i.val]!)
  | callee : Span (callee base) 84 e.1 →
      QEvent.ARM64.ObservedStep (QEvent.ARM64.program (callee base)) s t e →
      Step base s t (leafAccess e)

inductive Retires (base : Addr) : List Access → State → State → Prop
  | done (s : State) : Retires base [] s s
  | next : Step base s t event → Retires base tail t u → Retires base (event :: tail) s u

abbrev PeerWrite := Addr × BitVec 8

inductive Interleaves (base : Addr) : State → List Access → List (List PeerWrite) → State → Prop where
  | done (s : State) (tail : List PeerWrite) : Interleaves base s [] [tail] (applyStateWrites s tail)
  | cpu {s after final : State} {e : Access} {trace : List Access}
      {batch : List PeerWrite} {slots : List (List PeerWrite)} :
      Step base (applyStateWrites s batch) after e → Interleaves base after trace slots final →
      Interleaves base s (e :: trace) (batch :: slots) final

def setupTrace (base : Addr) (s : State) : List Access :=
  (List.range 10).map fun i =>
    (site base i, match i with
      | 0 => [(slot s 0, 8, true), (slot s 1, 8, true)]
      | 2 => [(inputAddress s, 8, false)]
      | 3 => [(slot s 5, 8, true), (slot s 6, 8, true)]
      | 6 => [(slot s 2, 8, true), (slot s 3, 8, true)]
      | _ => [])

def leafTrace (base : Addr) (s : State) (q : Input) : List Access :=
  ((QEvent.ARM64.path (reservation q)).map fun i =>
    (callee base + BitVec.ofNat 64 (4 * i), match i with
      | 0 => [(slot s 2, 8, false)]
      | 1 => [(slot s 3, 8, false)]
      | 2 => [(queueWord s 0, 8, false)]
      | 3 => [(queueWord s 16, 8, false)]
      | 11 => [(queueWord s 16, 8, true)]
      | 13 => [(queueWord s ((reservation q).last), 8, true)]
      | 14 => [(queueWord s ((reservation q).offset), 8, true)]
      | 15 => [(queueWord s ((reservation q).offset + 8), 8, true)]
      | 16 => [(slot s 4, 8, true)]
      | _ => []))

def returnTrace (base : Addr) (s : State) (q : Input) : List Access :=
  [(site base 10, [])] ++
  (if q.fits then
    [(site base 11, [(slot s 4, 8, false)]),
     (site base 12, [(slot s 5, 8, false), (slot s 6, 8, false)]),
     (site base 13, []),
     (site base 14, [(queueWord s (QRoom.headerBytes + q.header.count.toNat + 16), 8, true)])]
  else []) ++
  [(site base 15, [(slot s 0, 8, false), (slot s 1, 8, false)]), (site base 16, [])]

def fullTrace (base : Addr) (s : State) (q : Input) : List Access :=
  setupTrace base s ++ leafTrace base s q ++ returnTrace base s q

def stackWrites (s : State) (q : Input) (m : Memory) : Memory :=
  let savedFrame := m.write64 (slot s 0) (s.readReg64 .x29)
  let savedReturn := savedFrame.write64 (slot s 1) (s.readReg64 .lr)
  let savedQueue := savedReturn.write64 (slot s 5) (events s)
  let savedHandle := savedQueue.write64 (slot s 6) q.connection
  let requestedKind := savedHandle.write64 (slot s 2) kind
  requestedKind.write64 (slot s 3) (BitVec.ofNat 64 size)

def finalMemory (s : State) (q : Input) : Memory :=
  let m := stackWrites s q s.mem
  match reference q with
  | none => m
  | some c =>
    let counted := m.write64 (queueWord s 16) (BitVec.ofNat 64 c.count)
    let coded := counted.write64 (queueWord s (c.offset + 24)) c.record.code
    let sized := coded.write64 (queueWord s c.offset) c.record.size
    let tagged := sized.write64 (queueWord s (c.offset + 8)) c.record.kind
    let reserved := tagged.write64 (slot s 4) (BitVec.ofNat 64 c.offset)
    reserved.write64 (queueWord s (c.offset + 16)) c.record.connection

end Libp2p.QClose.ARM64
