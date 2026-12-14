import Models.QCloseX86_64
import Requirements.QEventX86_64Equal
import Proofs.MplexHeader

namespace Libp2p.QClose.X86_64

open X86
open MplexHeader (Span Disjoint)
open VarintLength.X86_64 (ambient applyStateWrites StateEq)

abbrev Addr := Val
abbrev Event := QEvent.X86_64.Event

def frame (s : Cpu) : Addr := s.regs.rsp - 40#64
def privateStack (s : Cpu) : Addr := s.regs.rsp - 48#64
def slot (s : Cpu) (i : Nat) : Addr := privateStack s + BitVec.ofNat 64 (8 * i)

def queueWord (s : Cpu) (off : Nat) : Addr := s.regs.rdi + BitVec.ofNat 64 off

def site (base : Addr) (i : Nat) : Addr := base + BitVec.ofNat 64 offsets[i]!

structure Entry (base : Addr) (s : Cpu) (q : Input) : Prop where
  queueLayout : QRoom.EventListCapacity q.header
  wrapper : HasImage base s.mem
  leafImage : QEvent.X86_64.ImageLoaded (callee base) s.mem
  running : s.ms = none
  pc : s.rip = base
  stackAligned : s.regs.rsp.toNat % 16 = 8
  frameExtent : 48 ≤ s.regs.rsp.toNat ∧ s.regs.rsp.toNat + 8 ≤ 2^64
  stateAligned : s.regs.rdi.toNat % 8 = 0
  inputAligned : s.regs.rsi.toNat % 8 = 0
  stateExtent : s.regs.rdi.toNat + q.header.size.toNat ≤ 2^64
  inputExtent : s.regs.rsi.toNat + 8 ≤ 2^64
  frameCanonical : ∀ i : Fin 56, canonical (privateStack s + BitVec.ofNat 64 i.val) = true
  stateCanonical : ∀ i < q.header.size.toNat, canonical (queueWord s i) = true
  calleeCanonical : canonical (callee base) = true
  calleeFullCanonical : canonical (callee base + 63#64) = true
  resumeCanonical : canonical (resume base) = true
  abandonCanonical : canonical (site base 15) = true
  returnCanonical : canonical (s.mem.readSize .q s.regs.rsp) = true
  inputWord : s.mem.readSize .q s.regs.rsi = q.connection
  sizeWord : s.mem.readSize .q (queueWord s 0) = q.header.size
  countWord : s.mem.readSize .q (queueWord s 16) = q.header.count
  stateFrame : Disjoint s.regs.rdi q.header.size.toNat (privateStack s) 56
  inputFrame : Disjoint s.regs.rsi 8 (privateStack s) 56
  inputState : Disjoint s.regs.rsi 8 s.regs.rdi q.header.size.toNat
  wrapperFrame : Disjoint base image.length (privateStack s) 56
  leafFrame : Disjoint (callee base) QEvent.X86_64.image.length (privateStack s) 56
  stateWrapper : Disjoint s.regs.rdi q.header.size.toNat base image.length
  stateLeaf : Disjoint s.regs.rdi q.header.size.toNat (callee base) QEvent.X86_64.image.length
  returnOutside : ¬ Span base image.length (s.mem.readSize .q s.regs.rsp) ∧
    ¬ Span (callee base) QEvent.X86_64.image.length (s.mem.readSize .q s.regs.rsp)

def observation (s : Cpu) (i : Instr) : Event :=
  match i.op with
  | .call (.rel _) => (s.rip, [(true, s.regs.rsp - 8#64, 8)])
  | _ => QEvent.X86_64.observation s i

inductive Step (base : Addr) : Cpu → Cpu → Event → Prop
  | caller {s : Cpu} (i : Fin 17)
      (running : s.ms = none) (pc : s.rip = site base i.val)
      (fetched : fetch base s = some instructions[i.val]!) :
      Step base s (step instructions[i.val]! s) (observation s instructions[i.val]!)
  | callee : Span (callee base) QEvent.X86_64.image.length e.1 →
      QEvent.X86_64.ObservedStep (callee base) s t e → Step base s t e

inductive Retires (base : Addr) : List Event → Cpu → Cpu → Prop
  | done (s : Cpu) : Retires base [] s s
  | next : Step base s t e → Retires base es t u → Retires base (e :: es) s u

abbrev PeerWrite := Addr × BitVec 8

inductive Interleaves (base : Addr) : Cpu → List Event → List (List PeerWrite) → Cpu → Prop where
  | done (s : Cpu) (tail : List PeerWrite) : Interleaves base s [] [tail] (applyStateWrites s tail)
  | cpu {s after final : Cpu} {e : Event} {es : List Event}
      {batch : List PeerWrite} {slots : List (List PeerWrite)} :
      Step base (applyStateWrites s batch) after e → Interleaves base after es slots final →
      Interleaves base s (e :: es) (batch :: slots) final

def setupTrace (base : Addr) (s : Cpu) : List Event :=
  (List.range 9).map fun i =>
    (site base i, match i with
      | 1 => [(false, s.regs.rsi, 8)]
      | 2 => [(true, slot s 4, 8)]
      | 3 => [(true, slot s 5, 8)]
      | 4 => [(true, slot s 1, 8)]
      | 5 => [(true, slot s 2, 8)]
      | 8 => [(true, privateStack s, 8)]
      | _ => [])

def leafTrace (base : Addr) (s : Cpu) (q : Input) : List Event :=
  (QEvent.X86_64.path (reservation q)).map fun i =>
    (callee base + BitVec.ofNat 64 QEvent.X86_64.offsets[i]!, match i with
      | 0 => [(false, slot s 1, 8)]
      | 1 => [(false, slot s 2, 8)]
      | 2 => [(false, queueWord s 0, 8)]
      | 3 => [(false, queueWord s 16, 8)]
      | 11 => [(true, queueWord s 16, 8)]
      | 12 => [(true, queueWord s (reservation q).last, 8)]
      | 13 => [(true, queueWord s (reservation q).offset, 8)]
      | 14 => [(true, queueWord s ((reservation q).offset + 8), 8)]
      | 15 => [(true, slot s 3, 8)]
      | 17 | 19 => [(false, privateStack s, 8)]
      | _ => [])

def returnTrace (base : Addr) (s : Cpu) (q : Input) : List Event :=
  [(site base 9, []), (site base 10, [])] ++
  (if q.fits then
    [(site base 11, [(false, slot s 3, 8)]),
     (site base 12, [(false, slot s 4, 8)]),
     (site base 13, [(false, slot s 5, 8)]),
     (site base 14, [(true, queueWord s ((reservation q).offset + 16), 8)])]
  else []) ++
  [(site base 15, []), (site base 16, [(false, s.regs.rsp, 8)])]

def fullTrace (base : Addr) (s : Cpu) (q : Input) : List Event :=
  setupTrace base s ++ leafTrace base s q ++ returnTrace base s q

def stackWrites (base : Addr) (s : Cpu) (q : Input) (m : Mem) : Mem :=
  let savedQueue := m.writeSize .q (slot s 4) s.regs.rdi
  let savedHandle := savedQueue.writeSize .q (slot s 5) q.connection
  let requestedKind := savedHandle.writeSize .q (slot s 1) kind
  let requestedSize := requestedKind.writeSize .q (slot s 2) (BitVec.ofNat 64 size)
  requestedSize.writeSize .q (privateStack s) (resume base)

def finalMemory (base : Addr) (s : Cpu) (q : Input) : Mem :=
  let m := stackWrites base s q s.mem
  match reference q with
  | none => m
  | some c =>
    let counted := m.writeSize .q (queueWord s 16) (BitVec.ofNat 64 c.count)
    let coded := counted.writeSize .q (queueWord s (c.offset + 24)) c.record.code
    let sized := coded.writeSize .q (queueWord s c.offset) c.record.size
    let tagged := sized.writeSize .q (queueWord s (c.offset + 8)) c.record.kind
    let reserved := tagged.writeSize .q (slot s 3) (BitVec.ofNat 64 c.offset)
    reserved.writeSize .q (queueWord s (c.offset + 16)) c.record.connection

end Libp2p.QClose.X86_64
