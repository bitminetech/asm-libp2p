import Models.PeerTopicARM64
import Models.StreamResetARM64Contract
import Requirements.PeerTopic
import Requirements.PeerReleaseARM64Equal

namespace Libp2p.PeerTopic.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)


abbrev ptr := HeapFree.ARM64.ptr
abbrev arg := HeapFree.ARM64.arg
abbrev input (s : State) := s.readReg64 .x2
def headerWords (s : State) (q : Request) : List Word :=
  [(ptr s)+16, (dest (ptr s) q), (dest (ptr s) q)+8, (dest (ptr s) q)+16, (dest (ptr s) q)+24, tail (ptr s) q, (dest (ptr s) q)+32]

def owned (s : State) (q : Request) (a : Word) :=
  fits q ∧ ((∃ x ∈ headerWords s q, Contains x 8 a) ∨
    ∃ i < q.n, a = dest (ptr s) q+40+word i)

def result (s : State) (q : Request) := reference Memory.write8 Memory.write64 (ptr s) q s.mem

structure CallBoundary (base : Word) (s : State) (q : Request) : Prop where
  code : HasImage base s.mem
  codeExtent : base.toNat + 144 ≤ 2^64
  start : s.pc = base
  running : s.status = .Running
  valid : Valid q
  stackAlignment : s.sp.toNat % 16 = 0
  fields : Inputs s.mem.read64 (ptr s) (arg s) (input s) q
  actionSpan : (ptr s).toNat + q.extent ≤ 2^64
  actionAlign : (ptr s).toNat % 8 = 0
  topicSpan : (arg s).toNat + 456 ≤ 2^64
  topicAlign : (arg s).toNat % 8 = 0
  requestSpan : (input s).toNat + 16 ≤ 2^64
  requestAlign : (input s).toNat % 8 = 0
  payload : ∀ i < q.n, s.mem.read8 ((arg s)+32+word i) = q.payload i
  buffers : ∀ x, Contains (ptr s) q.extent x → ¬Contains (arg s) 456 x ∧ ¬Contains (input s) 16 x
  borrowed : ∀ x, owned s q x → ¬Contains (arg s) 456 x ∧ ¬Contains (input s) 16 x
  name : s.mem.canRead ((arg s)+16) 8 = true
  offset : s.mem.canRead ((ptr s)+8) 8 = true
  count : s.mem.canRead ((ptr s)+16) 8 = true
  extent : s.mem.canRead ((ptr s)) 8 = true
  handle : s.mem.canRead ((input s)) 8 = true
  flag : s.mem.canRead ((input s)+8) 8 = true
  countW : fits q → s.mem.canWrite ((ptr s)+16) 8 = true
  sizeW : fits q → s.mem.canWrite ((dest (ptr s) q)) 8 = true
  kindW : fits q → s.mem.canWrite ((dest (ptr s) q)+8) 8 = true
  handleW : fits q → s.mem.canWrite ((dest (ptr s) q)+16) 8 = true
  flagW : fits q → s.mem.canWrite ((dest (ptr s) q)+24) 8 = true
  padW : fits q → s.mem.canWrite (tail (ptr s) q) 8 = true
  lengthW : fits q → s.mem.canWrite ((dest (ptr s) q)+32) 8 = true
  source : ∀ i < q.n, s.mem.canRead ((arg s)+32+word i) 1 = true
  destByte : fits q → ∀ i < q.n, s.mem.canWrite (dest (ptr s) q+40+word i) 1 = true
  separate : ∀ a, owned s q a → ¬Contains base 144 a ∧ ¬Contains (s.readReg64 .lr) 4 a
  returnOutside : ∀ i : Fin 36, s.readReg64 .lr ≠ base + word (4*i.val)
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
  | step {s t : State} {es : List Observation} (i : Fin 36)
      (pc : s.pc = b + BitVec.ofNat 64 (4*i.val))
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

def body (b : Word) (s : State) (q : Request) (i : Nat) : Nat → List Observation
  | 0 => [(b+104,[]), (b+108,[]), (b+128,[]), (b+132,[])]
  | n+1 => [(b+104,[]), (b+108,[]), (b+112,[.read ((arg s)+32+word i) 1]), (b+116,[.write (dest (ptr s) q+40+word i) 1]), (b+120,[]), (b+124,[])] ++
    body b s q (i+1) n

def events (b : Word) (s : State) (q : Request) : List Observation :=
  if fits q then [(b,[.read ((arg s)+16) 8]), (b+4,[]), (b+8,[]), (b+12,[.read ((ptr s)+8) 8]), (b+16,[.read ((ptr s)+16) 8]), (b+20,[]), (b+24,[.read ((ptr s)) 8]), (b+28,[]), (b+32,[]), (b+36,[]), (b+40,[]), (b+44,[.read ((input s)) 8]), (b+48,[.read ((input s)+8) 8]), (b+52,[]), (b+56,[.write ((ptr s)+16) 8]), (b+60,[.write ((dest (ptr s) q)) 8]), (b+64,[]), (b+68,[.write ((dest (ptr s) q)+8) 8]), (b+72,[.write ((dest (ptr s) q)+16) 8]), (b+76,[.write ((dest (ptr s) q)+24) 8]), (b+80,[]), (b+84,[.write (tail (ptr s) q) 8]), (b+88,[.write ((dest (ptr s) q)+32) 8]), (b+92,[]), (b+96,[]), (b+100,[])] ++ body b s q 0 q.n
  else [(b,[.read ((arg s)+16) 8]), (b+4,[]), (b+8,[]), (b+12,[.read ((ptr s)+8) 8]), (b+16,[.read ((ptr s)+16) 8]), (b+20,[]), (b+24,[.read ((ptr s)) 8]), (b+28,[]), (b+32,[]), (b+36,[]), (b+136,[]), (b+140,[])]

def Run (b : Word) (s t : State) (q : Request) :=
  Segment b s (events b s q) t

end Libp2p.PeerTopic.ARM64
