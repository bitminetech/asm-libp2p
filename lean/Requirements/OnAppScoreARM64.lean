import Models.OnAppScoreARM64
import Reference.OnAppScore
import Requirements.PeerARM64Equal

namespace Libp2p.OnAppScore.ARM64

open Arm64
open MplexHeader (Span Disjoint)
open Slot.ARM64 (x2 x3 x4 x5)
open VarintLength.ARM64 (applyStateWrites ambient)

variable [placement : Placement] [peerPlacement : Peer.ARM64.Placement]

def frame (s : State) : Val := s.sp - 48
def stack (s : State) : Val := s.sp - 128
abbrev node (s : State) := s.readReg64 .x0
abbrev input (s : State) := s.readReg64 .x1
def resultSlot (s : State) : Val := frame s + 32

def handle (s : State) : Val := s.mem.read64 (input s)
def bits (s : State) : Val := s.mem.read64 (input s + 8)
def header (s : State) (offset : Nat) : Val := s.mem.read64 (node s + BitVec.ofNat 64 offset)
def result (s : State) (g : Peer.Geometry) : Val := BitVec.ofNat 64 (Peer.lookup g (header s) (handle s))
def scoreAddress (s : State) (g : Peer.Geometry) : Val := node s + result s g + 120

structure Entry (base : Val) (s : State) (extent : Nat) (g : Peer.Geometry) : Prop where
  valid : Peer.Valid extent g
  loaded : HasImage base s.mem
  peer : Peer.ARM64.HasImage (leaf base) s.mem
  slot : Slot.ARM64.HasImage (Peer.ARM64.leaf (leaf base)) s.mem
  running : s.status = .Running
  entryPC : s.pc = base
  alignedStack : s.sp.toNat % 16 = 0
  stackExtent : 128 ≤ s.sp.toNat
  alignedState : (node s).toNat % 8 = 0
  alignedInput : (input s).toNat % 8 = 0
  stateExtent : (node s).toNat + extent ≤ 2^64
  inputExtent : (input s).toNat + 16 ≤ 2^64
  stackRead : ∀ i : Fin 16, s.mem.canRead (stack s + BitVec.ofNat 64 (8 * i.val)) 8 = true
  stackWrite : ∀ i : Fin 16, s.mem.canWrite (stack s + BitVec.ofNat 64 (8 * i.val)) 8 = true
  stateRead : ∀ i, i + 8 ≤ extent → s.mem.canRead (node s + BitVec.ofNat 64 i) 8 = true
  stateRead32 : ∀ i, i + 4 ≤ extent → s.mem.canRead (node s + BitVec.ofNat 64 i) 4 = true
  stateWrite : ∀ i, i + 8 ≤ extent → s.mem.canWrite (node s + BitVec.ofNat 64 i) 8 = true
  inputRead : s.mem.canRead (input s) 8 = true
  scoreRead : s.mem.canRead (input s + 8) 8 = true
  startWord : header s 1328 = BitVec.ofNat 64 g.start
  countWord : header s 1336 = BitVec.ofNat 64 g.count
  stateStack : Disjoint (node s) extent (stack s) 128
  inputStack : Disjoint (input s) 16 (stack s) 128
  inputState : Disjoint (input s) 16 (node s) extent
  imageStack : Disjoint base 56 (stack s) 128
  peerStack : Disjoint (leaf base) 96 (stack s) 128
  slotStack : Disjoint (Peer.ARM64.leaf (leaf base)) 76 (stack s) 128
  stateImages : Disjoint (node s) extent base 56 ∧ Disjoint (node s) extent (leaf base) 96 ∧
    Disjoint (node s) extent (Peer.ARM64.leaf (leaf base)) 76
  imagePeer : Disjoint base 56 (leaf base) 96
  imageSlot : Disjoint base 56 (Peer.ARM64.leaf (leaf base)) 76
  peerSlot : Disjoint (leaf base) 96 (Peer.ARM64.leaf (leaf base)) 76
  peerResume : ¬ Span (Peer.ARM64.leaf (leaf base)) 76 (Peer.ARM64.site (leaf base) 12)
  returnOutside : ¬ Span base 56 (s.readReg64 .lr) ∧ ¬ Span (leaf base) 96 (s.readReg64 .lr) ∧
    ¬ Span (Peer.ARM64.leaf (leaf base)) 76 (s.readReg64 .lr)

abbrev Access := Peer.ARM64.Access

inductive Step (base : Val) : State → State → Access → Prop
  | wrapper {s : State} (i : Fin 14)
      (running : s.status = .Running)
      (pc : s.pc = site base i)
      (fetched : (program base).fetchMem s.mem s.pc = some instructions[i.val]!)
      (grant : Peer.ARM64.granted s instructions[i.val]!) :
      Step base s ((program base).evalInst instructions[i.val]! s)
        (Peer.ARM64.observed s instructions[i.val]!)
  | peer : Peer.ARM64.Step (leaf base) s t event → Step base s t event

inductive Retires (base : Val) : List Access → State → State → Prop
  | done (s : State) : Retires base [] s s
  | next : Step base s t event → Retires base trace t u → Retires base (event :: trace) s u

def before (s : State) : Memory :=
  let m := (s.mem.write64 (frame s) (s.readReg64 .x29)).write64 (frame s + 8) (s.readReg64 .lr)
  (m.write64 (frame s + 16) (node s)).write64 (frame s + 24) (input s)

def ready (base : Val) (s : State) : State :=
  { (s.writeReg64 .x29 (frame s)).writeReg64 x2 (resultSlot s) with
    sp := frame s, pc := leaf base, mem := before s,
    regs := ((s.writeReg64 .x29 (frame s)).writeReg64 x2 (resultSlot s)).regs.write 30#5 (site base 5) }

def setupTrace (base : Val) (s : State) : List Access :=
  [(site base 0, [(frame s, 8, true), (frame s + 8, 8, true)]), (site base 1, []),
   (site base 2, [(frame s + 16, 8, true), (frame s + 24, 8, true)]), (site base 3, []),
   (site base 4, [])]

def tailTrace (base : Val) (s : State) (g : Peer.Geometry) : List Access :=
  [(site base 5, [(resultSlot s, 8, false)]), (site base 6, [])] ++
    (if result s g = 0 then [] else
      [(site base 7, [(frame s + 16, 8, false), (frame s + 24, 8, false)]),
       (site base 8, [(input s + 8, 8, false)]), (site base 9, []),
       (site base 10, [(scoreAddress s g, 8, true)])]) ++
    [(site base 11, []), (site base 12, [(frame s, 8, false), (frame s + 8, 8, false)]),
     (site base 13, [])]

def fullTrace (base : Val) (s : State) (g : Peer.Geometry) : List Access :=
  setupTrace base s ++ Peer.ARM64.fullTrace (leaf base) (ready base s) g ++ tailTrace base s g

abbrev PeerWrite := Peer.ARM64.PeerWrite

inductive Interleaves (base : Val) :
    State → List Access → List (List PeerWrite) → State → Prop where
  | done (s : State) (tail : List PeerWrite) :
      Interleaves base s [] [tail] (applyStateWrites s tail)
  | cpu : Step base (applyStateWrites s batch) after event →
      Interleaves base after trace slots final →
      Interleaves base s (event :: trace) (batch :: slots) final

end Libp2p.OnAppScore.ARM64
