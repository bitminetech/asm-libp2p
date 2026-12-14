import Models.GossipInReadyARM64
import Requirements.StreamIndexARM64Equal
import Requirements.PeerAtARM64Equal
import Proofs.MplexHeader

namespace Libp2p.GossipInReady.ARM64

open Arm64
open MplexHeader (Span Disjoint)
open VarintLength.ARM64 (applyStateWrites)

abbrev Access := Addr × List (Addr × Nat × Bool)
abbrev PeerWrite := Addr × BitVec 8

def frame (s : State) : Addr := s.sp - 64
def slot (s : State) (i : Nat) : Addr := frame s + BitVec.ofNat 64 (8 * i)
def stateAddr (s : State) : Addr := s.readReg64 .x0
def queryAddr (s : State) : Addr := s.readReg64 x1
def input (s : State) : Input := ⟨stateAddr s, queryAddr s, s.mem.read64⟩

structure Entry (base : Addr) (s : State) : Prop where
  layout : (input s).Geometry
  image : HasImage base s.mem
  streamImage : StreamIndex.ARM64.HasImage (streamEntry base) s.mem
  peerImage : PeerAt.ARM64.HasImage (peerEntry base) s.mem
  running : s.status = .Running
  pc : s.pc = base
  stackAligned : s.sp.toNat % 16 = 0
  stackExtent : 64 ≤ s.sp.toNat
  stackReadable : ∀ i : Fin 7, s.mem.canRead (slot s i.val) 8 = true
  stackWritable : ∀ i : Fin 7, s.mem.canWrite (slot s i.val) 8 = true
  stateReadable : ∀ offset width, offset + width ≤ (input s).bytes →
    s.mem.canRead (address (stateAddr s) offset) width = true
  queryReadable : s.mem.canRead (queryAddr s) 8 = true
  inboundWritable : s.mem.canWrite (input s).inboundAddress 8 = true
  flagsWritable : s.mem.canWrite (input s).flagsAddress 8 = true
  stateFrame : Disjoint (stateAddr s) (input s).bytes (frame s) 64
  queryFrame : Disjoint (queryAddr s) 8 (frame s) 64
  queryState : Disjoint (queryAddr s) 8 (stateAddr s) (input s).bytes
  frameImage : Disjoint (frame s) 64 base 96
  frameStream : Disjoint (frame s) 64 (streamEntry base) 44
  framePeer : Disjoint (frame s) 64 (peerEntry base) 28
  frameReturn : Disjoint (frame s) 64 (s.readReg64 .lr) 4
  stateImage : Disjoint (stateAddr s) (input s).bytes base 96
  stateStream : Disjoint (stateAddr s) (input s).bytes (streamEntry base) 44
  statePeer : Disjoint (stateAddr s) (input s).bytes (peerEntry base) 28
  stateReturn : Disjoint (stateAddr s) (input s).bytes (s.readReg64 .lr) 4
  returnOutside : ¬ Span base 96 (s.readReg64 .lr) ∧
    ¬ Span (streamEntry base) 44 (s.readReg64 .lr) ∧
    ¬ Span (peerEntry base) 28 (s.readReg64 .lr)

def observed (s : State) (op : Instr) : Access :=
  (s.pc, match op with
    | .stp .W64 _ _ mode =>
      let a := (evalAddrMode s mode).1
      [(a, 8, true), (a + 8, 8, true)]
    | .ldp .W64 _ _ _ mode =>
      let a := (evalAddrMode s mode).1
      [(a, 8, false), (a + 8, 8, false)]
    | .str width _ mode => [((evalAddrMode s mode).1, width.bytes, true)]
    | .ldr _ width _ _ mode => [((evalAddrMode s mode).1, width.bytes, false)]
    | _ => [])

def granted (s : State) (op : Instr) : Prop :=
  (∀ a n w, (a, n, w) ∈ (observed s op).2 →
    (if w then s.mem.canWrite a n else s.mem.canRead a n) = true) ∧
  (match op with
    | .stp .W64 _ _ mode | .ldp .W64 _ _ _ mode | .str _ _ mode | .ldr _ _ _ _ mode =>
      mode.baseReg = .sp → s.spAligned = true
    | _ => True)

def streamAccess (base : Addr) (o : StreamIndex.ARM64.Access) : Access :=
  (o.1, o.2.toList.map fun (a, n) => (a, n, o.1 == base + 32))

def peerAccess (base : Addr) (o : PeerAt.ARM64.Access) : Access :=
  (o.1, o.2.toList.map fun (a, n) => (a, n, o.1 == base + 16))

inductive Step (base : Addr) : State → State → Access → Prop
  | wrapper {s : State} (i : Fin 24)
      (running : s.status = .Running)
      (atSite : s.pc = site base i)
      (fetched : (program base).fetchMem s.mem s.pc = some instructions[i.val]!)
      (grant : granted s instructions[i.val]!) :
      Step base s ((program base).evalInst instructions[i.val]! s) (observed s instructions[i.val]!)
  | stream : Span (streamEntry base) 44 o.1 →
      StreamIndex.ARM64.ObservedStep (StreamIndex.ARM64.program (streamEntry base)) s t o →
      Step base s t (streamAccess (streamEntry base) o)
  | peer : Span (peerEntry base) 28 o.1 →
      PeerAt.ARM64.ObservedStep (PeerAt.ARM64.program (peerEntry base)) s t o →
      Step base s t (peerAccess (peerEntry base) o)

inductive Retires (base : Addr) : List Access → State → State → Prop
  | done (s : State) : Retires base [] s s
  | next : Step base s t e → Retires base rest t u → Retires base (e :: rest) s u

inductive Interleaves (base : Addr) : List Access → List (List PeerWrite) → State → State → Prop
  | done (s : State) (tail : List PeerWrite) : Interleaves base [] [tail] s (applyStateWrites s tail)
  | cpu : Step base (applyStateWrites s batch) t e →
      Interleaves base rest slots t u → Interleaves base (e :: rest) (batch :: slots) s u

def wrapperAccess (base : Addr) (s : State) (i : Nat) : Access :=
  (site base i, match i with
    | 0 => [(slot s 0, 8, true), (slot s 1, 8, true)]
    | 2 => [(slot s 2, 8, true), (slot s 3, 8, true)]
    | 5 => [(slot s 2, 8, false), (slot s 3, 8, false)]
    | 6 => [(queryAddr s, 8, false)]
    | 8 => [(address (stateAddr s) ((input s).streamOffset.toNat + streamPeerField), 8, false)]
    | 9 => [(slot s 5, 8, true)]
    | 13 => [(slot s 2, 8, false)]
    | 14 => [(slot s 4, 8, false)]
    | 15 => [(slot s 6, 8, false)]
    | 17 => [((input s).inboundAddress, 8, true)]
    | 18 => [((input s).flagsAddress, 8, false)]
    | 20 => [((input s).flagsAddress, 8, true)]
    | 22 => [(slot s 0, 8, false), (slot s 1, 8, false)]
    | _ => [])

def streamTrace (base : Addr) (s : State) : List Access :=
  StreamIndex.ARM64.path.map (streamAccess (streamEntry base) ∘
    StreamIndex.ARM64.eventAt (streamEntry base) (queryAddr s)
      (address (stateAddr s) StreamIndex.streamOffsetField) (slot s 4))

def peerTrace (base : Addr) (s : State) : List Access :=
  PeerAt.ARM64.path.map (peerAccess (peerEntry base) ∘
    PeerAt.ARM64.eventAt (peerEntry base) (slot s 5)
      (address (stateAddr s) PeerAt.peerOffsetField) (slot s 6))

def fullTrace (base : Addr) (s : State) : List Access :=
  (List.range 5).map (wrapperAccess base s) ++ streamTrace base s ++
    (List.range 8).map (fun i => wrapperAccess base s (i + 5)) ++ peerTrace base s ++
    (List.range 11).map (fun i => wrapperAccess base s (i + 13))

def savedMemory (s : State) : Memory :=
  let fp := s.mem.write64 (slot s 0) (s.readReg64 .x29)
  let lr := fp.write64 (slot s 1) (s.readReg64 .lr)
  let state := lr.write64 (slot s 2) (stateAddr s)
  state.write64 (slot s 3) (queryAddr s)

def streamMemory (s : State) : Memory :=
  (savedMemory s).write64 (slot s 4) (input s).streamIndex

def peerSetupMemory (s : State) : Memory :=
  (streamMemory s).write64 (slot s 5) (input s).peerIndex

def peerMemory (s : State) : Memory :=
  (peerSetupMemory s).write64 (slot s 6) (BitVec.ofNat 64 (input s).peerOffset)

def finalMemory (s : State) : Memory :=
  (input s).updates.foldl (fun memory (p, v) => memory.write64 p v) (peerMemory s)

def Protected (base : Addr) (s : State) (a : Addr) : Prop :=
  Span base 96 a ∨ Span (streamEntry base) 44 a ∨ Span (peerEntry base) 28 a ∨
  Span (s.readReg64 .lr) 4 a ∨ Span (frame s) 64 a ∨
  Span (stateAddr s) (input s).bytes a ∨ Span (queryAddr s) 8 a

def Run (base : Addr) (s t : State) : Prop := Retires base (fullTrace base s) s t

end Libp2p.GossipInReady.ARM64
