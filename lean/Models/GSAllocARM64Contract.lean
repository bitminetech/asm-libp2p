import Models.GSAllocARM64
import Models.StreamResetARM64Contract
import Requirements.GSAlloc
import Requirements.PeerReleaseARM64Equal

namespace Libp2p.GSAlloc.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)


abbrev ptr := HeapFree.ARM64.ptr
abbrev out (s : State) := s.readReg64 .x1
abbrev arg (s : State) := out s+8
def owned (s : State) (q : Request) (a : Word) :=
  Contains (out s) 8 a ∨ ∃ i, Slot q i ∧ Contains (ptr s+word i) 8 a

def result (s : State) (q : Request) :=
  expected Memory.write64 (ptr s) (out s) q s.mem

structure CallBoundary (base : Word) (s : State) (q : Request) : Prop where
  code : HasImage base s.mem
  codeExtent : base.toNat + 268 ≤ 2^64
  start : s.pc = base
  running : s.status = .Running
  valid : Valid q
  stackAlignment : s.sp.toNat % 16 = 0
  fields : Inputs s.mem.read64 (ptr s) (arg s) q
  stateSpan : (ptr s).toNat + q.extent ≤ 2^64
  argSpan : (arg s).toNat + 8 ≤ 2^64
  outSpan : (out s).toNat + 16 ≤ 2^64
  aligned : (ptr s).toNat % 8 = 0 ∧ (arg s).toNat % 8 = 0 ∧ (out s).toNat % 8 = 0
  request : ∀ a, Contains (arg s) 8 a → ¬owned s q a
  output : ∀ i, Slot q i → ∀ a, Contains (ptr s+word i) 8 a → ¬Contains (out s) 8 a
  readArg : s.mem.canRead (arg s) 8 = true
  writeOut : s.mem.canWrite (out s) 8 = true
  slotRights : ∀ i, Slot q i → s.mem.canRead (ptr s+word i) 8 = true ∧
    s.mem.canWrite (ptr s+word i) 8 = true
  separate : ∀ a, owned s q a → ¬Contains base 268 a ∧ ¬Contains (s.readReg64 .lr) 4 a
  returnOutside : ∀ i : Fin 67, s.readReg64 .lr ≠ base + word (4 * i.val)
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0

def accesses (s : State) (i : Instr) : List Access :=
  match i with
  | .stp .W64 _ _ mode =>
    let a := (evalAddrMode s mode).1
    [.write a 8, .write (a+8) 8]
  | _ => PeerRelease.ARM64.accesses s i

def grant (s : State) (i : Instr) : Prop :=
  match i with
  | .stp .W64 _ _ mode =>
    let a := (evalAddrMode s mode).1
    s.spAligned = true ∧ s.mem.canWrite a 8 = true ∧ s.mem.canWrite (a+8) 8 = true
  | .ldp .W64 false _ _ _ => s.spAligned = true ∧ PeerRelease.ARM64.permitted s i
  | _ => PeerRelease.ARM64.permitted s i

inductive Segment (b : Word) : State → List Observation → State → Prop
  | stop (s) : Segment b s [] s
  | step {s t : State} {es : List Observation} (i : Fin 67)
      (pc : s.pc = b + BitVec.ofNat 64 (4 * i.val))
      (live : s.status = .Running)
      (fetched : (program b).fetchMem s.mem s.pc = some instructions[i.val])
      (permitted : grant s instructions[i.val])
      (rest : Segment b ((program b).evalInst instructions[i.val] s) es t) :
      Segment b s ((s.pc, accesses s instructions[i.val]) :: es) t

def Preserved (s t : State) : Prop :=
  t.pc = s.readReg64 .lr ∧ ambient t = ambient s ∧
  ∀ i : BitVec 5, 16 ≤ i.toNat → t.readReg64 (.gpr i) = s.readReg64 (.gpr i)


def Footprint (s t : State) (q : Request) : Prop :=
  (∀ a, t.mem.perm a = s.mem.perm a) ∧
  (∀ a, ¬owned s q a → t.mem.cells a = s.mem.cells a)

def record (b : Word) (s : State) (q : Request) : Action → List Observation
  | .start =>
      [(b,[]),
      (b+4,[.read ((arg s)) 8]),
      (b+8,[]),
      (b+12,[]),
      (b+16,[]),
      (b+20,[.read ((ptr s)+1472) 8])]
  | .grow _ =>
      [(b+24,[]),
      (b+28,[]),
      (b+32,[]),
      (b+36,[]),
      (b+40,[]),
      (b+44,[]),
      (b+48,[]),
      (b+52,[]),
      (b+56,[])]
  | .ready _ =>
      [(b+24,[]),
      (b+28,[]),
      (b+32,[]),
      (b+36,[]),
      (b+40,[]),
      (b+60,[])]
  | .tooLarge =>
      [(b+24,[]),
      (b+28,[]),
      (b+256,[.write ((out s)) 8]),
      (b+260,[]),
      (b+264,[])]
  | .advance k =>
      [(b+64,[.read ((ptr s)+word (head k)) 8]),
      (b+68,[]),
      (b+72,[]),
      (b+76,[]),
      (b+80,[]),
      (b+84,[]),
      (b+88,[]),
      (b+92,[]),
      (b+96,[])]
  | .exhausted k =>
      [(b+64,[.read ((ptr s)+word (head k)) 8]),
      (b+68,[]),
      (b+72,[]),
      (b+76,[]),
      (b+80,[]),
      (b+256,[.write ((out s)) 8]),
      (b+260,[]),
      (b+264,[])]
  | .take k pos =>
      [(b+64,[.read ((ptr s)+word (head k)) 8]),
      (b+68,[]),
      (b+72,[]),
      (b+100,[.read ((ptr s)+1464) 8]),
      (b+104,[]),
      (b+108,[]),
      (b+112,[.write ((out s)) 8]),
      (b+116,[]),
      (b+120,[.read ((ptr s)+word (q.start+pos+8)) 8]),
      (b+124,[.write ((ptr s)+word (head k)) 8]),
      (b+128,[]),
      (b+132,[])] ++
      (q.next pos).elim [] (fun y => [(b+136,[]),
      (b+140,[]),
      (b+144,[]),
      (b+148,[.write ((ptr s)+word (q.start+y+16)) 8])])
  | .split k pos =>
      [(b+172,[]),
      (b+176,[]),
      (b+180,[]),
      (b+184,[]),
      (b+188,[]),
      (b+192,[]),
      (b+196,[.write ((ptr s)+word (head k)) 8]),
      (b+200,[]),
      (b+204,[]),
      (b+208,[]),
      (b+212,[.write ((ptr s)+word (q.start+pos+2^k)) 8]),
      (b+216,[]),
      (b+220,[.write ((ptr s)+word (q.start+pos+2^k+8)) 8]),
      (b+224,[.write ((ptr s)+word (q.start+pos+2^k+16)) 8]),
      (b+228,[])]
  | .finish _ pos =>
      [(b+172,[]),
      (b+176,[]),
      (b+232,[.write ((ptr s)+word (q.start+pos)) 8]),
      (b+236,[.read ((ptr s)+1976) 8]),
      (b+240,[]),
      (b+244,[.write ((ptr s)+1976) 8]),
      (b+248,[]),
      (b+252,[])]
  | .init pos =>
      [(b+152,[.read ((arg s)) 8]),
      (b+156,[]),
      (b+160,[.write ((ptr s)+word (q.start+pos+16)) 8]),
      (b+164,[.write ((ptr s)+word (q.start+pos+24)) 8]),
      (b+168,[.write ((ptr s)+word (q.start+pos+32)) 8])]
def events (b : Word) (s : State) (q : Request) := (plan q).flatMap (record b s q)
def Run (b : Word) (s t : State) (q : Request) := Segment b s (events b s q) t


def Inside (s : State) (q : Request) : Access → Prop
  | .read a n => n = 8 ∧ (a = arg s ∨ ∃ i, Slot q i ∧ a = ptr s + word i)
  | .write a n => n = 8 ∧ (a = out s ∨ ∃ i, Slot q i ∧ a = ptr s + word i)

def Safe (s : State) (q : Request) (es : List Observation) : Prop :=
  ∀ o ∈ es, ∀ a ∈ o.2, Inside s q a

end Libp2p.GSAlloc.ARM64
