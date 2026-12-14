import Reference.QReset
import Models.QResetX86_64
import Requirements.QEventX86_64Equal
import Proofs.MplexHeader

namespace Libp2p.QReset.X86_64
open X86
open MplexHeader (Span Disjoint)
open VarintLength.X86_64 (ambient applyStateWrites)

variable [Placement]

abbrev Event := QEvent.X86_64.Event
abbrev PeerWrite := Val × BitVec 8

def frame (s : Cpu) : Val := s.regs.rsp - 72

def stack (s : Cpu) : Val := s.regs.rsp - 80

def slot (s : Cpu) (n : Nat) : Val := stack s + BitVec.ofNat 64 n

def queue (s : Cpu) (n : Nat) : Val := s.regs.rdi + BitVec.ofNat 64 n

def site (base : Val) (i : Nat) : Val := base + BitVec.ofNat 64 offsets[i]!

def resume (base : Val) : Val := base + 50

structure Entry (base : Val) (s : Cpu) (q : Input) : Prop where
  layout : QRoom.EventListCapacity q.header
  wrapper : HasImage base s.mem
  callee : QEvent.X86_64.ImageLoaded (leaf base) s.mem
  running : s.ms = none
  pc : s.rip = base
  stackAligned : s.regs.rsp.toNat % 16 = 8
  stackExtent : 80 ≤ s.regs.rsp.toNat ∧ s.regs.rsp.toNat + 8 ≤ 2^64
  stateAligned : s.regs.rdi.toNat % 8 = 0
  inputAligned : s.regs.rsi.toNat % 8 = 0
  stateExtent : s.regs.rdi.toNat + q.header.size.toNat ≤ 2^64
  inputExtent : s.regs.rsi.toNat + 8 ≤ 2^64
  stackCanonical : ∀ i : Fin 88, canonical (slot s i.val) = true
  stateCanonical : ∀ i < q.header.size.toNat, canonical (queue s i) = true
  inputCanonical : ∀ i : Fin 8, canonical (s.regs.rsi + BitVec.ofNat 64 i.val) = true
  calleeCanonical : canonical (leaf base) = true
  leafFailureCanonical : canonical (leaf base + 63) = true
  resumeCanonical : canonical (resume base) = true
  failureCanonical : canonical (site base 15) = true
  returnCanonical : canonical (s.mem.readSize .q s.regs.rsp) = true
  inputWord : s.mem.readSize .q s.regs.rsi = q.stream
  sizeWord : s.mem.readSize .q (queue s 0) = q.header.size
  countWord : s.mem.readSize .q (queue s 16) = q.header.count
  stateStack : Disjoint s.regs.rdi q.header.size.toNat (stack s) 88
  inputStack : Disjoint s.regs.rsi 8 (stack s) 88
  inputState : Disjoint s.regs.rsi 8 s.regs.rdi q.header.size.toNat
  wrapperStack : Disjoint base image.length (stack s) 88
  leafStack : Disjoint (leaf base) QEvent.X86_64.image.length (stack s) 88
  stateWrapper : Disjoint s.regs.rdi q.header.size.toNat base image.length
  stateLeaf : Disjoint s.regs.rdi q.header.size.toNat (leaf base) QEvent.X86_64.image.length
  imageSeparate : Disjoint base image.length (leaf base) QEvent.X86_64.image.length
  returnOutside : ¬ Span base image.length (s.mem.readSize .q s.regs.rsp) ∧
    ¬ Span (leaf base) QEvent.X86_64.image.length (s.mem.readSize .q s.regs.rsp)

def observed (s : Cpu) (i : Instr) : Event :=
  match i.op with
  | .call (.rel _) => (s.rip, [(true, s.regs.rsp - 8, 8)])
  | _ => QEvent.X86_64.observation s i

inductive Step (base : Val) : Cpu → Cpu → Event → Prop
  | wrapper {s : Cpu} (i : Fin 17) (running : s.ms = none) (pc : s.rip = site base i.val)
      (fetched : fetch base s = some instructions[i.val]!) :
      Step base s (X86.step instructions[i.val]! s) (observed s instructions[i.val]!)
  | callee : Span (leaf base) QEvent.X86_64.image.length e.1 →
      QEvent.X86_64.ObservedStep (leaf base) s t e → Step base s t e

inductive Retires (base : Val) : List Event → Cpu → Cpu → Prop
  | done (s : Cpu) : Retires base [] s s
  | next : Step base s t event → Retires base trace t u → Retires base (event :: trace) s u

inductive Interleaves (base : Val) : Cpu → List Event → List (List PeerWrite) → Cpu → Prop
  | done (s : Cpu) (tail : List PeerWrite) : Interleaves base s [] [tail] (applyStateWrites s tail)
  | cpu : Step base (applyStateWrites s batch) t e → Interleaves base t trace slots u →
      Interleaves base s (e :: trace) (batch :: slots) u

def setupTrace (base : Val) (s : Cpu) : List Event :=
  (List.range 9).map fun i =>
    (site base i, match i with
    | 1 => [(false, s.regs.rsi, 8)]
    | 2 => [(true, slot s 64, 8)]
    | 3 => [(true, slot s 72, 8)]
    | 4 => [(true, slot s 40, 8)]
    | 5 => [(true, slot s 48, 8)]
    | 8 => [(true, slot s 0, 8)]
    | _ => [])

def leafTrace (base : Val) (s : Cpu) (q : Input) : List Event :=
  (QEvent.X86_64.path (reservation q)).map fun i =>
    (leaf base + BitVec.ofNat 64 QEvent.X86_64.offsets[i]!, match i with
    | 0 => [(false, slot s 40, 8)]
    | 1 => [(false, slot s 48, 8)]
    | 2 => [(false, queue s 0, 8)]
    | 3 => [(false, queue s 16, 8)]
    | 11 => [(true, queue s 16, 8)]
    | 12 => [(true, queue s (reservation q).last, 8)]
    | 13 => [(true, queue s (reservation q).offset, 8)]
    | 14 => [(true, queue s ((reservation q).offset + 8), 8)]
    | 15 => [(true, slot s 56, 8)]
    | 17 | 19 => [(false, slot s 0, 8)]
    | _ => [])

def returnTrace (base : Val) (s : Cpu) (q : Input) : List Event :=
  [(site base 9, []), (site base 10, [])] ++
  (if q.fits then
    [(site base 11, [(false, slot s 64, 8)]), (site base 12, [(false, slot s 56, 8)]),
     (site base 13, [(false, slot s 72, 8)]),
     (site base 14, [(true, queue s (QRoom.headerBytes + q.header.count.toNat + 16), 8)])]
  else []) ++
  [(site base 15, []), (site base 16, [(false, s.regs.rsp, 8)])]

def fullTrace (base : Val) (s : Cpu) (q : Input) : List Event :=
  setupTrace base s ++ leafTrace base s q ++ returnTrace base s q

def stackWrites (base : Val) (s : Cpu) (q : Input) (m : Mem) : Mem :=
  let savedQueue := m.writeSize .q (slot s 64) s.regs.rdi
  let savedStream := savedQueue.writeSize .q (slot s 72) q.stream
  let requestedKind := savedStream.writeSize .q (slot s 40) kind
  let requestedSize := requestedKind.writeSize .q (slot s 48) (BitVec.ofNat 64 size)
  requestedSize.writeSize .q (slot s 0) (resume base)

def finalMemory (base : Val) (s : Cpu) (q : Input) : Mem :=
  let m := stackWrites base s q s.mem
  match reference q with
  | none => m
  | some c =>
    let counted := m.writeSize .q (queue s 16) (BitVec.ofNat 64 c.count)
    let coded := counted.writeSize .q (queue s (c.offset + 24)) c.record.code
    let sized := coded.writeSize .q (queue s c.offset) c.record.size
    let tagged := sized.writeSize .q (queue s (c.offset + 8)) c.record.kind
    let reserved := tagged.writeSize .q (slot s 56) (BitVec.ofNat 64 c.offset)
    reserved.writeSize .q (queue s (c.offset + 16)) c.record.stream

end Libp2p.QReset.X86_64
