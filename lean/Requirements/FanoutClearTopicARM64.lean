import Models.FanoutClearTopicARM64
import Requirements.PeerTopicAtARM64Equal
import Requirements.WantsPartialARM64
import Proofs.MplexHeader

namespace Libp2p.FanoutClearTopic.ARM64

open Arm64
open MplexHeader (Span Disjoint)
open VarintLength.ARM64 (applyStateWrites)

abbrev Addr := BitVec 64
abbrev Access := Addr × List (Addr × Nat × Bool)
abbrev PeerWrite := Addr × BitVec 8

def frame (s : State) : Addr := s.sp - 80
def slot (s : State) (i : Nat) : Addr := address (frame s) (8*i)

def input (s : State) : Input := ⟨s.readReg64 .x0, s.readReg64 x1, s.mem.read64⟩

structure Entry (base : Addr) (s : State) : Prop where
  geometry : (input s).Geometry
  image : HasImage base s.mem
  leafImage : PeerTopicAt.ARM64.HasImage (leaf base) s.mem
  running : s.status = .Running
  pc : s.pc = base
  stackAligned : s.sp.toNat % 16 = 0
  stackExtent : 80 ≤ s.sp.toNat
  stackReadable : ∀ i : Fin 9, s.mem.canRead (slot s i.val) 8 = true
  stackWritable : ∀ i : Fin 9, s.mem.canWrite (slot s i.val) 8 = true
  stateReadable : ∀ offset width, offset + width ≤ (input s).bytes →
    s.mem.canRead (address (input s).state offset) width = true
  queryReadable : ∀ offset width, offset + width ≤ 16 →
    s.mem.canRead (address (input s).query offset) width = true
  countWritable : s.mem.canWrite (input s).countAddress 8 = true
  flagsWritable : ∀ n, n < (input s).peers → s.mem.canWrite ((input s).flagsAddress n) 8 = true
  frameState : Disjoint (frame s) 80 (input s).state (input s).bytes
  frameQuery : Disjoint (frame s) 80 (input s).query 16
  frameCode : Disjoint (frame s) 80 base 132
  frameLeaf : Disjoint (frame s) 80 (leaf base) 36
  stateCode : Disjoint (input s).state (input s).bytes base 132
  stateLeaf : Disjoint (input s).state (input s).bytes (leaf base) 36
  stateQuery : Disjoint (input s).state (input s).bytes (input s).query 16
  wrapperLeaf : Disjoint base 132 (leaf base) 36
  returnOutside : ¬ Span base 132 (s.readReg64 .lr) ∧
    ¬ Span (leaf base) 36 (s.readReg64 .lr)
  returnFrame : Disjoint (s.readReg64 .lr) 4 (frame s) 80
  returnState : Disjoint (s.readReg64 .lr) 4 (input s).state (input s).bytes

def site (base : Addr) (i : Nat) : Addr := address base (4*i)

abbrev observed := WantsPartial.ARM64.observed
abbrev granted := WantsPartial.ARM64.granted

def leafAccess (base : Addr) (o : PeerTopicAt.ARM64.Access) : Access :=
  (o.1, o.2.toList.map fun (a, n) => (a, n, o.1 == base + 24))

inductive Step (base : Addr) : State → State → Access → Prop
  | wrapper {s : State} (i : Fin 33)
      (running : s.status = .Running)
      (atSite : s.pc = site base i)
      (fetched : (program base).fetchMem s.mem s.pc = some instructions[i.val]!)
      (grant : granted s instructions[i.val]!) :
      Step base s ((program base).evalInst instructions[i.val]! s) (observed s instructions[i.val]!)
  | peerTopic : Span (leaf base) 36 o.1 →
      PeerTopicAt.ARM64.ObservedStep (PeerTopicAt.ARM64.program (leaf base)) s t o →
      Step base s t (leafAccess (leaf base) o)

inductive Retires (base : Addr) : List Access → State → State → Prop
  | done (s : State) : Retires base [] s s
  | next : Step base s t event → Retires base rest t u → Retires base (event :: rest) s u

inductive Interleaves (base : Addr) : List Access → List (List PeerWrite) → State → State → Prop
  | done (s : State) (tail : List PeerWrite) : Interleaves base [] [tail] s (applyStateWrites s tail)
  | cpu : Step base (applyStateWrites s batch) t event →
      Interleaves base rest slots t u → Interleaves base (event :: rest) (batch :: slots) s u

def access (base : Addr) (s : State) (n i : Nat) : Access :=
  (site base i, match i with
    | 0 => [(slot s 0, 8, true), (slot s 1, 8, true)]
    | 2 => [(slot s 2, 8, true), (slot s 3, 8, true)]
    | 3 => [(slot s 4, 8, true), (slot s 5, 8, true)]
    | 5 => [((input s).query, 8, false), (address (input s).query 8, 8, false)]
    | 8 => [(address (input s).state peerCountField, 8, false)]
    | 11 => [(slot s 6, 8, true), (slot s 7, 8, true)]
    | 16 => [(slot s 8, 8, false)]
    | 18 => [((input s).flagsAddress n, 8, false)]
    | 22 => [((input s).flagsAddress n, 8, true)]
    | 23 => [((input s).countAddress, 8, false)]
    | 25 => [((input s).countAddress, 8, true)]
    | 29 => [(slot s 4, 8, false), (slot s 5, 8, false)]
    | 30 => [(slot s 2, 8, false), (slot s 3, 8, false)]
    | 31 => [(slot s 0, 8, false), (slot s 1, 8, false)]
    | _ => [])

def nestedTrace (base : Addr) (s : State) : List Access :=
  PeerTopicAt.ARM64.path.map (leafAccess (leaf base) ∘
    PeerTopicAt.ARM64.eventAt (leaf base) (slot s 6) (input s).state (slot s 8))

def iteration (base : Addr) (s : State) (n : Nat) : List Access :=
  [8,9,10,11,12,13,14,15].map (access base s n) ++ nestedTrace base s ++
    [16,17,18,19,20].map (access base s n) ++
    (if member ((input s).flags n) then [21,22,23,24,25] else []).map (access base s n) ++
    [26,27].map (access base s n)

def fullTrace (base : Addr) (s : State) : List Access :=
  (List.range 8).map (access base s 0) ++
    (List.range (input s).peers).flatMap (iteration base s) ++
    [8,9,10,28,29,30,31,32].map (access base s 0)

def Protected (base : Addr) (s : State) (a : Addr) : Prop :=
  Span base 132 a ∨ Span (leaf base) 36 a ∨ Span (s.readReg64 .lr) 4 a ∨
    Span (frame s) 80 a ∨ Span (input s).state (input s).bytes a ∨ Span (input s).query 16 a

end Libp2p.FanoutClearTopic.ARM64
