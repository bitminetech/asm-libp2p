import Models.FanoutClearTopicX86_64
import Requirements.PeerTopicAtX86_64Equal
import Proofs.MplexHeader

namespace Libp2p.FanoutClearTopic.X86_64

open X86
open MplexHeader (Span Disjoint)

abbrev Event := PeerTopicAt.X86_64.Event
abbrev PeerWrite := Val × BitVec 8

def frame (s : Cpu) : Val := s.regs.rsp - 64
def slot (s : Cpu) (i : Nat) : Val := address (frame s) (8*i)
def returnPC (s : Cpu) : Val := s.mem.readSize .q s.regs.rsp

def input (s : Cpu) : Input := ⟨s.regs.rdi, s.regs.rsi, s.mem.readSize .q⟩

structure Entry (base : Val) (s : Cpu) : Prop where
  geometry : (input s).Geometry
  image : HasImage base s.mem
  leafImage : PeerTopicAt.X86_64.ImageLoaded (leaf base) s.mem
  running : s.ms = none
  pc : s.rip = base
  stackAligned : s.regs.rsp.toNat % 16 = 8
  stackExtent : 64 ≤ s.regs.rsp.toNat ∧ s.regs.rsp.toNat + 8 ≤ 2^64
  stackCanonical : ∀ i : Fin 72, canonical (address (frame s) i.val) = true
  stateCanonical : ∀ offset < (input s).bytes, canonical (address (input s).state offset) = true
  queryCanonical : ∀ i : Fin 16, canonical (address (input s).query i.val) = true
  wrapperCanonical : ∀ i : Fin 123, canonical (address base i.val) = true
  leafCanonical : canonical (leaf base) = true
  returnCanonical : canonical (returnPC s) = true
  frameState : Disjoint (frame s) 72 (input s).state (input s).bytes
  frameQuery : Disjoint (frame s) 72 (input s).query 16
  frameCode : Disjoint (frame s) 72 base 123
  frameLeaf : Disjoint (frame s) 72 (leaf base) 32
  stateCode : Disjoint (input s).state (input s).bytes base 123
  stateLeaf : Disjoint (input s).state (input s).bytes (leaf base) 32
  stateQuery : Disjoint (input s).state (input s).bytes (input s).query 16
  wrapperLeaf : Disjoint base 123 (leaf base) 32
  returnOutside : ¬ Span base 123 (returnPC s) ∧ ¬ Span (leaf base) 32 (returnPC s)
  returnFrame : Disjoint (returnPC s) 1 (frame s) 72
  returnState : Disjoint (returnPC s) 1 (input s).state (input s).bytes

def site (base : Val) (i : Nat) : Val := address base offsets[i]!

def observation (s : Cpu) (i : Instr) : Event :=
  let next := s.rip + BitVec.ofNat 64 i.len
  (s.rip, match i.op with
    | .push .q _ | .call _ => [(true, s.regs.rsp - 8, 8)]
    | .pop .q _ | .ret => [(false, s.regs.rsp, 8)]
    | .bin .cmp size dest src | .bin .test size dest src =>
      YamuxHeader.X86_64.operandAccess false size s next dest ++
        YamuxHeader.X86_64.operandAccess false size s next src
    | _ => YamuxHeader.X86_64.candidateDataAccess i s)

inductive Step (base : Val) : Cpu → Cpu → Event → Prop
  | wrapper {s : Cpu} (index : Fin 37)
      (running : s.ms = none)
      (atSite : s.rip = site base index.val)
      (fetched : fetch base s = some instructions[index.val]!) :
      Step base s (step instructions[index.val]! s) (observation s instructions[index.val]!)
  | peerTopic : Span (leaf base) 32 event.1 →
      PeerTopicAt.X86_64.ObservedStep (leaf base) s t event →
      Step base s t event

inductive Retires (base : Val) : List Event → Cpu → Cpu → Prop
  | done (s : Cpu) : Retires base [] s s
  | next : Step base s t event → Retires base rest t u → Retires base (event :: rest) s u

def applyWrites (s : Cpu) (ws : List PeerWrite) : Cpu :=
  ws.foldl (fun state w => {state with mem := state.mem.write w.1 w.2}) s

inductive Interleaves (base : Val) : List Event → List (List PeerWrite) → Cpu → Cpu → Prop
  | done (s : Cpu) (tail : List PeerWrite) : Interleaves base [] [tail] s (applyWrites s tail)
  | cpu : Step base (applyWrites s batch) t event →
      Interleaves base rest slots t u → Interleaves base (event :: rest) (batch :: slots) s u

def accessData (i : Nat) (stack : Nat → Val) (state query row count : Val) :
    List (Bool × Val × Nat) :=
  match i with
  | 0 => [(true, stack 7, 8)]
  | 1 => [(true, stack 6, 8)]
  | 2 => [(true, stack 5, 8)]
  | 3 => [(true, stack 4, 8)]
  | 6 => [(false, query, 8)]
  | 7 => [(false, address query 8, 8)]
  | 10 => [(false, address state peerCountField, 8)]
  | 12 => [(true, stack 1, 8)]
  | 13 => [(true, stack 2, 8)]
  | 17 => [(true, stack 0, 8)]
  | 18 => [(false, stack 3, 8)]
  | 20 => [(false, row, 8)]
  | 24 => [(true, row, 8)]
  | 25 => [(false, count, 8)]
  | 27 => [(true, count, 8)]
  | 32 => [(false, stack 4, 8)]
  | 33 => [(false, stack 5, 8)]
  | 34 => [(false, stack 6, 8)]
  | 35 => [(false, stack 7, 8)]
  | 36 => [(false, stack 8, 8)]
  | _ => []

def access (base : Val) (s : Cpu) (n i : Nat) : Event :=
  (site base i, accessData i (slot s) (input s).state (input s).query
    ((input s).flagsAddress n) (input s).countAddress)

def nestedTrace (base : Val) (s : Cpu) : List Event :=
  PeerTopicAt.X86_64.path.map
    (PeerTopicAt.X86_64.eventAt (leaf base) (slot s 1) (input s).state (slot s 3) (slot s 0))

def iteration (base : Val) (s : Cpu) (n : Nat) : List Event :=
  (List.range 8).map (fun i => access base s n (10 + i)) ++ nestedTrace base s ++
    [18,19,20,21,22].map (access base s n) ++
    (if member ((input s).flags n) then [23,24,25,26,27] else []).map (access base s n) ++
    [28,29].map (access base s n)

def fullTrace (base : Val) (s : Cpu) : List Event :=
  (List.range 10).map (access base s 0) ++
    (List.range (input s).peers).flatMap (iteration base s) ++
    [10,11,30,31,32,33,34,35,36].map (access base s 0)

def Protected (base : Val) (s : Cpu) (a : Val) : Prop :=
  Span base 123 a ∨ Span (leaf base) 32 a ∨ Span (returnPC s) 1 a ∨
    Span (frame s) 72 a ∨ Span (input s).state (input s).bytes a ∨ Span (input s).query 16 a

end Libp2p.FanoutClearTopic.X86_64
