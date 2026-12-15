import Models.ConnProposeMuxerARM64
import Models.StreamResetARM64Contract
import Requirements.ConnProposeMuxer
import Requirements.PeerReleaseARM64Equal

namespace Libp2p.ConnProposeMuxer.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)


abbrev ptr := HeapFree.ARM64.ptr
abbrev arg := HeapFree.ARM64.arg
abbrev input (s : State) := s.readReg64 .x2
def owned (s : State) (q : Request) (a : Word) :=
  Contains ((ptr s)+8) 8 a ∨ Contains ((ptr s)+152) 8 a ∨
    (fits q ∧ Contains (dest (ptr s) q) 34 a)

def result (s : State) (q : Request) := reference Memory.write64 Memory.write8 (ptr s) q s.mem

def booked (s : State) (q : Request) := book Memory.write64 (ptr s) q s.mem

structure CallBoundary (base : Word) (s : State) (q : Request) : Prop where
  code : HasImage base s.mem
  codeExtent : base.toNat + 116 ≤ 2^64
  start : s.pc = base
  running : s.status = .Running
  valid : Valid q
  stackAlignment : s.sp.toNat % 16 = 0
  fields : Inputs s.mem.read64 s.mem.read8 (ptr s) (arg s) (input s) q
  connSpan : (ptr s).toNat + 1680 ≤ 2^64
  connAlign : (ptr s).toNat % 8 = 0
  tableSpan : (arg s).toNat + 80 ≤ 2^64
  tableAlign : (arg s).toNat % 8 = 0
  muxerSpan : (input s).toNat + 8 ≤ 2^64
  muxerAlign : (input s).toNat % 8 = 0
  buffers : ∀ a, Contains (ptr s) 1680 a → ¬Contains (arg s) 80 a
  borrowed : ∀ a, Contains (input s) 8 a → ¬Contains (ptr s) 1680 a ∧ ¬Contains (arg s) 80 a
  flags : s.mem.canRead ((ptr s)+8) 8 = true
  used : s.mem.canRead ((ptr s)+152) 8 = true
  muxers : s.mem.canRead ((input s)) 8 = true
  flagsW : s.mem.canWrite ((ptr s)+8) 8 = true
  usedW : s.mem.canWrite ((ptr s)+152) 8 = true
  frameR : ∀ i < 34, s.mem.canRead (address (source (arg s) q) i) 1 = true
  frameW : fits q → ∀ i < 34, s.mem.canWrite (address (dest (ptr s) q) i) 1 = true
  separate : ∀ a, owned s q a → ¬Contains base 116 a ∧ ¬Contains (s.readReg64 .lr) 4 a
  returnOutside : ∀ i : Fin 29, s.readReg64 .lr ≠ base + word (4*i.val)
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
  | step {s t : State} {es : List Observation} (i : Fin 29)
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

def copying (b src dst : Word) (i : Nat) : Nat → List Observation
  | 0 => [(b+76,[]),(b+80,[])]
  | n+1 => [(b+76,[]),(b+80,[]),(b+84,[.read (address src i) 1]),
      (b+88,[.write (address dst i) 1]),(b+92,[]),(b+96,[])] ++ copying b src dst (i+1) n

def start (b : Word) (s : State) (q : Request) : List Observation :=
  [(b,[.read ((ptr s)+152) 8]), (b+4,[]), (b+8,[])] ++
    if fits q then
      [(b+12,[.read ((ptr s)+8) 8]), (b+16,[]), (b+20,[.read ((input s)) 8]), (b+24,[]), (b+28,[])] ++
      (if yamux q then [] else [(b+32,[])]) ++ [(b+36,[]), (b+40,[])] ++
      (if mplex q then [(b+44,[])] else []) ++
      [(b+48,[.write ((ptr s)+8) 8]), (b+52,[]), (b+56,[.write ((ptr s)+152) 8]), (b+60,[]), (b+64,[]), (b+68,[]), (b+72,[])]
    else [(b+100,[]), (b+104,[])]

def finish (b : Word) (_s : State) : List Observation := [(b+108,[]), (b+112,[])]

def events (b : Word) (s : State) (q : Request) : List Observation :=
  start b s q ++ if fits q then
    copying b (source (arg s) q) (dest (ptr s) q) 0 34 ++ finish b s else []

def Run (b : Word) (s t : State) (q : Request) :=
  Segment b s (events b s q) t

end Libp2p.ConnProposeMuxer.ARM64
