import Models.OnAppScoreX86_64
import Reference.OnAppScore
import Requirements.PeerX86_64Equal

namespace Libp2p.OnAppScore.X86_64

open X86
open MplexHeader (Disjoint Span)

variable [placement : Placement] [peerPlacement : Peer.X86_64.Placement]

abbrev node (s : Cpu) := s.regs.rdi
abbrev input (s : Cpu) := s.regs.rsi
def frame (s : Cpu) : Val := s.regs.rsp - 56
def childSP (s : Cpu) : Val := s.regs.rsp - 64
def stack (s : Cpu) : Val := s.regs.rsp - 160
def output (s : Cpu) : Val := frame s + 48
def ret (s : Cpu) : Val := s.mem.readSize .q s.regs.rsp

def handle (s : Cpu) : Val := s.mem.readSize .q (input s)
def bits (s : Cpu) : Val := s.mem.readSize .q (input s + 8)
def header (s : Cpu) (off : Nat) : Val := s.mem.readSize .q (node s + BitVec.ofNat 64 off)
def result (s : Cpu) (g : Peer.Geometry) : Val := BitVec.ofNat 64 (Peer.lookup g (header s) (handle s))
def scoreAddress (s : Cpu) (g : Peer.Geometry) : Val := node s + result s g + 120

def before (base : Val) (s : Cpu) : Mem :=
  let saved := s.mem.writeSize .q (frame s + 32) (node s)
  (saved.writeSize .q (frame s + 40) (input s)).writeSize .q (childSP s) (base + 24)

structure Entry (base : Val) (s : Cpu) (extent : Nat) (g : Peer.Geometry) : Prop where
  valid : Peer.Valid extent g
  loaded : HasImage base s.mem
  peer : Peer.X86_64.HasImage (leaf base) s.mem
  slot : Slot.X86_64.ImageLoaded (Peer.X86_64.leaf (leaf base)) s.mem
  running : s.ms = none
  entryPC : s.rip = base
  alignedStack : s.regs.rsp.toNat % 16 = 8
  stackExtent : 160 ≤ s.regs.rsp.toNat ∧ s.regs.rsp.toNat + 8 ≤ 2^64
  alignedState : (node s).toNat % 8 = 0
  alignedInput : (input s).toNat % 8 = 0
  stateExtent : (node s).toNat + extent ≤ 2^64
  inputExtent : (input s).toNat + 16 ≤ 2^64
  stateAccess : ∀ i : Fin extent, canonical (node s + BitVec.ofNat 64 i.val) = true
  inputAccess : ∀ i : Fin 16, canonical (input s + BitVec.ofNat 64 i.val) = true
  stackAccess : ∀ i : Fin 168, canonical (stack s + BitVec.ofNat 64 i.val) = true
  peerPC : canonical (leaf base) = true
  slotPC : canonical (Peer.X86_64.leaf (leaf base)) = true
  peerJoin : canonical (leaf base + 93) = true
  peerResume : canonical (leaf base + 65) = true
  slotSkip : canonical (Peer.X86_64.leaf (leaf base) + 44) = true
  resumePC : canonical (base + 24) = true
  missPC : canonical (base + 52) = true
  returnPC : canonical (ret s) = true
  startWord : header s 1328 = BitVec.ofNat 64 g.start
  countWord : header s 1336 = BitVec.ofNat 64 g.count
  stateStack : Disjoint (node s) extent (stack s) 168
  inputStack : Disjoint (input s) 16 (stack s) 168
  inputState : Disjoint (input s) 16 (node s) extent
  codeStack : Disjoint base image.length (stack s) 168
  peerStack : Disjoint (leaf base) Peer.X86_64.image.length (stack s) 168
  slotStack : Disjoint (Peer.X86_64.leaf (leaf base)) Slot.X86_64.image.length (stack s) 168
  stateCode : Disjoint (node s) extent base image.length ∧
    Disjoint (node s) extent (leaf base) Peer.X86_64.image.length ∧
    Disjoint (node s) extent (Peer.X86_64.leaf (leaf base)) Slot.X86_64.image.length
  codePeer : Disjoint base image.length (leaf base) Peer.X86_64.image.length
  codeSlot : Disjoint base image.length (Peer.X86_64.leaf (leaf base)) Slot.X86_64.image.length
  peerSlot : Disjoint (leaf base) Peer.X86_64.image.length (Peer.X86_64.leaf (leaf base)) Slot.X86_64.image.length
  returnOutside : ¬ Span base image.length (ret s) ∧ ¬ Span (leaf base) Peer.X86_64.image.length (ret s) ∧
    ¬ Span (Peer.X86_64.leaf (leaf base)) Slot.X86_64.image.length (ret s)

abbrev Event := Slot.X86_64.Event

def site (base : Val) (i : Fin 15) : Val := base + BitVec.ofNat 64 offsets[i.val]!

inductive Step (base : Val) : Cpu → Cpu → Event → Prop
  | wrapper {s : Cpu} (i : Fin 15) (running : s.ms = none) (pc : s.rip = site base i)
      (fetched : fetch base s = some instructions[i.val]!) :
      Step base s (X86.step instructions[i.val]! s) (Peer.X86_64.observation s instructions[i.val]!)
  | peer : Peer.X86_64.Step (leaf base) s t event → Step base s t event

inductive Retires (base : Val) : List Event → Cpu → Cpu → Prop
  | done (s : Cpu) : Retires base [] s s
  | next : Step base s t event → Retires base trace t u → Retires base (event :: trace) s u

def ready (base : Val) (s : Cpu) : Cpu :=
  let initial := step ⟨.bin .sub .q (.reg .rsp) (.imm 56), 4⟩ s
  { initial with
    regs := { s.regs with rsp := childSP s, rdx := output s }
    rip := leaf base
    mem := before base s }

def setupTrace (base : Val) (s : Cpu) : List Event :=
  [(site base 0, []), (site base 1, [(true, frame s + 32, 8)]),
   (site base 2, [(true, frame s + 40, 8)]), (site base 3, []),
   (site base 4, [(true, childSP s, 8)])]

def tailTrace (base : Val) (s : Cpu) (g : Peer.Geometry) : List Event :=
  [(site base 5, [(false, output s, 8)]), (site base 6, []), (site base 7, [])] ++
    (if result s g = 0 then [] else
      [(site base 8, [(false, frame s + 32, 8)]), (site base 9, [(false, frame s + 40, 8)]),
       (site base 10, [(false, input s + 8, 8)]), (site base 11, [(true, scoreAddress s g, 8)])]) ++
    [(site base 12, []), (site base 13, []), (site base 14, [(false, s.regs.rsp, 8)])]

def fullTrace (base : Val) (s : Cpu) (g : Peer.Geometry) : List Event :=
  setupTrace base s ++ Peer.X86_64.trace (leaf base) (ready base s) g ++ tailTrace base s g

end Libp2p.OnAppScore.X86_64
