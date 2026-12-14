import Models.OnSentX86_64
import Requirements.ConnX86_64
import Reference.OnSent

namespace Libp2p.OnSent.X86_64

open X86
open MplexHeader (Disjoint Span)
open VarintLength.X86_64 (applyStateWrites)

abbrev Event := Slot.X86_64.Event

def frame (s : Cpu) : Val := s.regs.rsp - 56#64

def stack (s : Cpu) : Val := s.regs.rsp - 64#64

def extentStack (s : Cpu) : Val := s.regs.rsp - 128#64

def stackWord (s : Cpu) (offset : Nat) : Val := frame s + BitVec.ofNat 64 offset

def stateWord (s : Cpu) (offset : Nat) : Val := s.regs.rdi + BitVec.ofNat 64 offset

def wordsAt (s : Cpu) (offset : Nat) : Val := s.mem.readSize .q (stateWord s offset)

def request (s : Cpu) (g : Conn.Geometry) : Input :=
  ⟨g, ⟨s.mem.readSize .q (s.regs.rsi + 16#64), s.mem.readSize .q (s.regs.rsi + 24#64)⟩⟩

def site (base : Val) (i : Nat) : Val := base + BitVec.ofNat 64 offsets[i]!

structure Entry (base : Val) (s : Cpu) (extent : Nat) (g : Conn.Geometry) : Prop where
  valid : Conn.Valid extent g
  wrapper : HasImage base s.mem
  lookupCode : Conn.X86_64.HasImage (conn base) s.mem
  slotCode : Slot.X86_64.ImageLoaded (Conn.X86_64.leaf (conn base)) s.mem
  running : s.ms = none
  entryPC : s.rip = base
  alignedStack : s.regs.rsp.toNat % 16 = 8
  frameExtent : 128 ≤ s.regs.rsp.toNat ∧ s.regs.rsp.toNat + 8 ≤ 2^64
  alignedState : s.regs.rdi.toNat % 8 = 0
  alignedInput : s.regs.rsi.toNat % 8 = 0
  stateExtent : s.regs.rdi.toNat + extent ≤ 2^64
  inputExtent : s.regs.rsi.toNat + eventBytes ≤ 2^64
  frameCanonical : ∀ i : Fin 136, canonical (extentStack s + BitVec.ofNat 64 i.val) = true
  stateCanonical : ∀ i : Fin extent, canonical (stateWord s i.val) = true
  inputCanonical : ∀ i : Fin eventBytes, canonical (s.regs.rsi + BitVec.ofNat 64 i.val) = true
  onSentResume : canonical (site base 6) = true
  onSentMiss : canonical (site base 19) = true
  onSentFinish : canonical (site base 20) = true
  connPC : canonical (conn base) = true
  slotPC : canonical (Conn.X86_64.leaf (conn base)) = true
  connResume : canonical (conn base + 53#64) = true
  slotSkip : canonical (Conn.X86_64.leaf (conn base) + 44#64) = true
  returnPC : canonical (s.mem.readSize .q s.regs.rsp) = true
  startWord : wordsAt s 1296 = BitVec.ofNat 64 g.start
  countWord : wordsAt s 1304 = BitVec.ofNat 64 g.count
  stateFrame : Disjoint s.regs.rdi extent (extentStack s) 136
  inputFrame : Disjoint s.regs.rsi eventBytes (extentStack s) 136
  inputState : Disjoint s.regs.rsi eventBytes s.regs.rdi extent
  wrapperFrame : Disjoint base image.length (extentStack s) 136
  lookupFrame : Disjoint (conn base) Conn.X86_64.image.length (extentStack s) 136
  slotFrame : Disjoint (Conn.X86_64.leaf (conn base)) Slot.X86_64.image.length (extentStack s) 136
  stateWrapper : Disjoint s.regs.rdi extent base image.length
  stateLookup : Disjoint s.regs.rdi extent (conn base) Conn.X86_64.image.length
  stateSlot : Disjoint s.regs.rdi extent (Conn.X86_64.leaf (conn base)) Slot.X86_64.image.length
  wrapperLookup : Disjoint base image.length (conn base) Conn.X86_64.image.length
  wrapperSlot : Disjoint base image.length (Conn.X86_64.leaf (conn base)) Slot.X86_64.image.length
  codeSeparate : Disjoint (conn base) Conn.X86_64.image.length
    (Conn.X86_64.leaf (conn base)) Slot.X86_64.image.length
  returnOutside : ¬ Span base image.length (s.mem.readSize .q s.regs.rsp) ∧
    ¬ Span (conn base) Conn.X86_64.image.length (s.mem.readSize .q s.regs.rsp) ∧
    ¬ Span (Conn.X86_64.leaf (conn base)) Slot.X86_64.image.length (s.mem.readSize .q s.regs.rsp)

inductive Step (base : Val) : Cpu → Cpu → Event → Prop
  | caller {s : Cpu} (i : Fin 22) (running : s.ms = none)
      (pc : s.rip = site base i.val) (fetched : fetch base s = some instructions[i.val]!) :
      Step base s (step instructions[i.val]! s) (Conn.X86_64.observation s instructions[i.val]!)
  | callee : Conn.X86_64.Step (conn base) s t event → Step base s t event

inductive Retires (base : Val) : List Event → Cpu → Cpu → Prop
  | done (s : Cpu) : Retires base [] s s
  | next : Step base s t event → Retires base tail t u → Retires base (event :: tail) s u

abbrev PeerWrite := Val × BitVec 8

inductive Interleaves (base : Val) : Cpu → List Event → List (List PeerWrite) → Cpu → Prop where
  | done (s : Cpu) (tail : List PeerWrite) : Interleaves base s [] [tail] (applyStateWrites s tail)
  | cpu {s after final : Cpu} {e : Event} {es : List Event}
      {batch : List PeerWrite} {slots : List (List PeerWrite)} :
      Step base (applyStateWrites s batch) after e → Interleaves base after es slots final →
      Interleaves base s (e :: es) (batch :: slots) final

def spills (base : Val) (s : Cpu) : Mem :=
  let m := s.mem.writeSize .q (stackWord s 32) s.regs.rdi
  let m := m.writeSize .q (stackWord s 40) s.regs.rsi
  m.writeSize .q (stack s) (site base 6)

def calleeEntryState (base : Val) (s : Cpu) : Cpu :=
  let first := step instructions[0]! s
  { first with
    rip := conn base
    regs := { s.regs with rsp := stack s, rsi := s.regs.rsi + 16#64, rdx := stackWord s 48 }
    mem := spills base s }

def setupTrace (base : Val) (s : Cpu) : List Event :=
  (List.range 6).map fun i =>
    (site base i, match i with
      | 1 => [(true, stackWord s 32, 8)]
      | 2 => [(true, stackWord s 40, 8)]
      | 5 => [(true, stack s, 8)]
      | _ => [])

def returnTrace (base : Val) (s : Cpu) (g : Conn.Geometry) : List Event :=
  [(site base 6, [(false, stackWord s 48, 8)]), (site base 7, []), (site base 8, [])] ++
    (match reference (request s g) (wordsAt s) with
      | none => [(site base 19, [])]
      | some update =>
        [(site base 9, [(false, stackWord s 32, 8)]),
         (site base 10, [(false, stackWord s 40, 8)]),
         (site base 11, [(false, stateWord s update.address, 8)]),
         (site base 12, [(false, s.regs.rsi + 24#64, 8)]),
         (site base 13, []), (site base 14, []), (site base 15, []),
         (site base 16, [(true, stateWord s update.address, 8)]),
         (site base 17, []), (site base 18, [])]) ++
    [(site base 20, []), (site base 21, [(false, s.regs.rsp, 8)])]

def fullTrace (base : Val) (s : Cpu) (g : Conn.Geometry) : List Event :=
  setupTrace base s ++ Conn.X86_64.trace (conn base) (calleeEntryState base s) g ++ returnTrace base s g

def finalMemory (base : Val) (s : Cpu) (g : Conn.Geometry) : Mem :=
  let m := Conn.X86_64.returnMemory (conn base) (calleeEntryState base s) g
  match reference (request s g) (wordsAt s) with
  | none => m
  | some update => m.writeSize .q (stateWord s update.address) update.value

abbrev PeerSafe := Conn.X86_64.PeerSafe

def CodeSafe (base a : Val) : Prop :=
  ¬ Span base image.length a ∧ Conn.X86_64.CodeSafe (conn base) a

end Libp2p.OnSent.X86_64
