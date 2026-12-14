import Models.GossipInReadyX86_64
import Requirements.StreamIndexX86_64Equal
import Requirements.PartialFlagsX86_64Equal
import Requirements.PeerAtX86_64Equal
import Proofs.MplexHeader

namespace Libp2p.GossipInReady.X86_64

open X86
open MplexHeader (Span Disjoint)
open VarintLength.X86_64 (applyStateWrites)

abbrev Addr := Val
abbrev Access := Bool × Addr × Nat
abbrev Event := Addr × List Access
abbrev PeerWrite := Addr × BitVec 8
abbrev Rights := PartialFlags.X86_64.Rights

def site (base : Addr) (i : Nat) : Addr := base + BitVec.ofNat 64 offsets[i]!
def frame (s : Cpu) : Addr := s.regs.rsp - 48
def slot (s : Cpu) (i : Nat) : Addr := frame s + BitVec.ofNat 64 (8 * i)
def stateAddr (s : Cpu) : Addr := s.regs.rdi
def queryAddr (s : Cpu) : Addr := s.regs.rsi
def input (s : Cpu) : Input := ⟨stateAddr s, queryAddr s, s.mem.readSize .q⟩

def streamFieldAddress (s : Cpu) : Addr :=
  address (stateAddr s) ((input s).streamOffset.toNat + streamPeerField)

def callerReturn (s : Cpu) : Addr := s.mem.readSize .q s.regs.rsp

structure Entry (rights : Rights) (base : Addr) (s : Cpu) : Prop where
  layout : (input s).Geometry
  wrapperImage : HasImage base s.mem
  streamImage : StreamIndex.X86_64.ImageLoaded (streamEntry base) s.mem
  peerImage : PeerAt.X86_64.ImageLoaded (peerEntry base) s.mem
  running : s.ms = none
  pc : s.rip = base
  stackAligned : s.regs.rsp.toNat % 16 = 8
  stackExtent : 48 ≤ s.regs.rsp.toNat ∧ s.regs.rsp.toNat + 8 ≤ 2^64
  stackCanonical : ∀ i : Fin 56, canonical (frame s + BitVec.ofNat 64 i.val) = true
  stateCanonical : ∀ i < (input s).bytes, canonical (stateAddr s + BitVec.ofNat 64 i) = true
  queryCanonical : ∀ i : Fin 8, canonical (queryAddr s + BitVec.ofNat 64 i.val) = true
  streamCanonical : canonical (streamEntry base) = true
  peerCanonical : canonical (peerEntry base) = true
  resumeCanonical : canonical (streamResume base) = true ∧ canonical (peerResume base) = true
  returnCanonical : canonical (callerReturn s) = true
  stackReadable : ∀ i : Fin 7, rights.read (slot s i.val) 8
  stackWritable : ∀ i : Fin 6, rights.write (slot s i.val) 8
  stateReadable : ∀ off width, off + width ≤ (input s).bytes →
    rights.read (address (stateAddr s) off) width
  queryReadable : ∀ off width, off + width ≤ 8 →
    rights.read (address (queryAddr s) off) width
  inboundWritable : rights.write (input s).inboundAddress 8
  flagsWritable : rights.write (input s).flagsAddress 8
  executable : ∀ a, (Span base image.length a ∨
      Span (streamEntry base) StreamIndex.X86_64.image.length a ∨
      Span (peerEntry base) PeerAt.X86_64.image.length a) → rights.execute a 1
  stateFrame : Disjoint (stateAddr s) (input s).bytes (frame s) 56
  stateImage : Disjoint (stateAddr s) (input s).bytes base image.length
  stateStream : Disjoint (stateAddr s) (input s).bytes (streamEntry base) StreamIndex.X86_64.image.length
  statePeer : Disjoint (stateAddr s) (input s).bytes (peerEntry base) PeerAt.X86_64.image.length
  queryFrame : Disjoint (queryAddr s) 8 (frame s) 56
  frameImage : Disjoint (frame s) 56 base image.length
  frameStream : Disjoint (frame s) 56 (streamEntry base) StreamIndex.X86_64.image.length
  framePeer : Disjoint (frame s) 56 (peerEntry base) PeerAt.X86_64.image.length
  returnOutside : ¬ Span base image.length (callerReturn s) ∧
    ¬ Span (streamEntry base) StreamIndex.X86_64.image.length (callerReturn s) ∧
    ¬ Span (peerEntry base) PeerAt.X86_64.image.length (callerReturn s)


def observation (s : Cpu) (op : Instr) : Event :=
  let next := s.rip + BitVec.ofNat 64 op.len
  let access := YamuxHeader.X86_64.operandAccess
  match op.op with
  | .call (.rel _) => (s.rip, [(true, s.regs.rsp - 8, 8)])
  | .bin .and size dst src => (s.rip, access false size s next dst ++
      access false size s next src ++ access true size s next dst)
  | .bin .add size dst src => (s.rip, access false size s next dst ++ access false size s next src)
  | _ => PeerAt.X86_64.observation s op

def grant (rights : Rights) (e : Event) : Prop :=
  ∀ w a n, (w,a,n) ∈ e.2 → if w then rights.write a n else rights.read a n

inductive Step (rights : Rights) (base : Addr) : Cpu → Cpu → Event → Prop
  | wrapper {s : Cpu} (i : Fin 21) (running : s.ms = none)
      (pc : s.rip = site base i.val) (fetched : fetch base s = some instructions[i.val]!)
      (access : grant rights (observation s instructions[i.val]!))
      (code : ∀ j : Fin instructions[i.val]!.len,
        rights.execute (s.rip + BitVec.ofNat 64 j.val) 1) :
      Step rights base s (step instructions[i.val]! s) (observation s instructions[i.val]!)
  | stream {s t : Cpu} {event : Event}
      (inside : Span (streamEntry base) StreamIndex.X86_64.image.length event.1)
      (access : grant rights event)
      (code : ∀ j : Fin StreamIndex.X86_64.image.length,
        rights.execute (streamEntry base + BitVec.ofNat 64 j.val) 1)
      (run : StreamIndex.X86_64.ObservedStep (streamEntry base) s t event) :
      Step rights base s t event
  | peer {s t : Cpu} {event : Event}
      (inside : Span (peerEntry base) PeerAt.X86_64.image.length event.1)
      (access : grant rights event)
      (code : ∀ j : Fin PeerAt.X86_64.image.length,
        rights.execute (peerEntry base + BitVec.ofNat 64 j.val) 1)
      (run : PeerAt.X86_64.ObservedStep (peerEntry base) s t event) :
      Step rights base s t event

inductive Retires (rights : Rights) (base : Addr) : List Event → Cpu → Cpu → Prop
  | done (s : Cpu) : Retires rights base [] s s
  | next : Step rights base s t e → Retires rights base rest t u → Retires rights base (e :: rest) s u

inductive Interleaves (rights : Rights) (base : Addr) : List Event → List (List PeerWrite) → Cpu → Cpu → Prop
  | done (s : Cpu) (tail : List PeerWrite) :
      Interleaves rights base [] [tail] s (applyStateWrites s tail)
  | cpu : Step rights base (applyStateWrites s batch) t e →
      Interleaves rights base rest slots t u → Interleaves rights base (e :: rest) (batch :: slots) s u

def wrapperAccess (base : Addr) (s : Cpu) (i : Nat) : Event :=
  (site base i, match i with
    | 1 => [(true, slot s 1, 8)]
    | 2 => [(true, slot s 2, 8)]
    | 4 | 12 => [(true, slot s 0, 8)]
    | 5 | 14 => [(false, slot s 1, 8)]
    | 6 => [(false, slot s 2, 8)]
    | 7 => [(false, queryAddr s, 8)]
    | 8 => [(false, streamFieldAddress s, 8)]
    | 9 => [(true, slot s 4, 8)]
    | 13 => [(false, slot s 5, 8)]
    | 15 => [(false, slot s 3, 8)]
    | 16 => [(true, (input s).inboundAddress, 8)]
    | 17 => [(false, (input s).flagsAddress, 8), (true, (input s).flagsAddress, 8)]
    | 20 => [(false, slot s 6, 8)]
    | _ => [])

def streamTrace (base : Addr) (s : Cpu) : List Event :=
  StreamIndex.X86_64.path.map (StreamIndex.X86_64.eventAt (streamEntry base) (queryAddr s)
    (address (stateAddr s) StreamIndex.streamOffsetField) (slot s 3) (slot s 0))

def peerTrace (base : Addr) (s : Cpu) : List Event :=
  PeerAt.X86_64.path.map (PeerAt.X86_64.eventAt (peerEntry base) (slot s 4)
    (address (stateAddr s) PeerAt.peerOffsetField) (slot s 5) (slot s 0))

def fullTrace (base : Addr) (s : Cpu) : List Event :=
  (List.range 5).map (wrapperAccess base s) ++ streamTrace base s ++
    (List.range 8).map (fun i => wrapperAccess base s (i + 5)) ++ peerTrace base s ++
    (List.range 8).map (fun i => wrapperAccess base s (i + 13))

def savedMemory (s : Cpu) : Mem :=
  let state := s.mem.writeSize .q (slot s 1) (stateAddr s)
  state.writeSize .q (slot s 2) (queryAddr s)

def streamSetupMemory (base : Addr) (s : Cpu) : Mem :=
  (savedMemory s).writeSize .q (slot s 0) (streamResume base)

def streamMemory (base : Addr) (s : Cpu) : Mem :=
  (streamSetupMemory base s).writeSize .q (slot s 3) (input s).streamIndex

def peerSetupMemory (base : Addr) (s : Cpu) : Mem :=
  let query := (streamMemory base s).writeSize .q (slot s 4) (input s).peerIndex
  query.writeSize .q (slot s 0) (peerResume base)

def peerMemory (base : Addr) (s : Cpu) : Mem :=
  (peerSetupMemory base s).writeSize .q (slot s 5) (BitVec.ofNat 64 (input s).peerOffset)

def finalMemory (base : Addr) (s : Cpu) : Mem :=
  (input s).updates.foldl (fun m (p,v) => m.writeSize .q p v) (peerMemory base s)

def Protected (base : Addr) (s : Cpu) (address : Addr) : Prop :=
  Span base image.length address ∨ Span (streamEntry base) StreamIndex.X86_64.image.length address ∨
  Span (peerEntry base) PeerAt.X86_64.image.length address ∨ Span (frame s) 56 address ∨
  Span (stateAddr s) (input s).bytes address ∨ Span (queryAddr s) 8 address

def Run (rights : Rights) (base : Addr) (s t : Cpu) : Prop :=
  Retires rights base (fullTrace base s) s t

end Libp2p.GossipInReady.X86_64
