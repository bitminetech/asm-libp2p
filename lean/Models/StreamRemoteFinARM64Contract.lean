import Models.StreamRemoteFinARM64
import Models.StreamResetARM64Contract
import Requirements.StreamRemoteFin
import Requirements.PeerReleaseARM64Equal

namespace Libp2p.StreamRemoteFin.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)


abbrev ptr := HeapFree.ARM64.ptr
abbrev arg := HeapFree.ARM64.arg
abbrev input (s : State) := s.readReg64 .x2
def owned (s : State) (q : Request) (a : Word) :=
  Contains ((ptr s)+24) 8 a ∨ Contains ((arg s)+16) 8 a ∨
    (fits q ∧ (Contains (dest (arg s) q) 8 a ∨ Contains ((dest (arg s) q)+8) 8 a ∨ Contains ((dest (arg s) q)+16) 8 a))

def result (s : State) (q : Request) := reference Memory.write64 (ptr s) (arg s) q s.mem

structure CallBoundary (base : Word) (s : State) (q : Request) : Prop where
  code : HasImage base s.mem
  codeExtent : base.toNat + 136 ≤ 2^64
  start : s.pc = base
  running : s.status = .Running
  valid : Valid q
  stackAlignment : s.sp.toNat % 16 = 0
  fields : Inputs s.mem.read64 (ptr s) (arg s) (input s) q
  streamSpan : (ptr s).toNat + 368 ≤ 2^64
  streamAlign : (ptr s).toNat % 8 = 0
  actionSpan : (arg s).toNat + q.extent ≤ 2^64
  actionAlign : (arg s).toNat % 8 = 0
  handleSpan : (input s).toNat + 8 ≤ 2^64
  handleAlign : (input s).toNat % 8 = 0
  buffers : ∀ a, Contains (ptr s) 368 a → ¬Contains (arg s) q.extent a
  borrowed : ∀ a, Contains (input s) 8 a → ¬Contains (ptr s) 368 a ∧ ¬Contains (arg s) q.extent a
  flags : s.mem.canRead ((ptr s)+24) 8 = true
  kind : s.mem.canRead ((ptr s)+32) 8 = true
  size : s.mem.canRead ((arg s)) 8 = true
  offset : s.mem.canRead ((arg s)+8) 8 = true
  count : s.mem.canRead ((arg s)+16) 8 = true
  handle : s.mem.canRead ((input s)) 8 = true
  countW : fits q → s.mem.canWrite ((arg s)+16) 8 = true
  sizeW : fits q → s.mem.canWrite ((dest (arg s) q)) 8 = true
  kindW : fits q → s.mem.canWrite ((dest (arg s) q)+8) 8 = true
  handleW : fits q → s.mem.canWrite ((dest (arg s) q)+16) 8 = true
  flagsW : s.mem.canWrite ((ptr s)+24) 8 = true
  separate : ∀ a, owned s q a → ¬Contains base 136 a ∧ ¬Contains (s.readReg64 .lr) 4 a
  returnOutside : ∀ i : Fin 34, s.readReg64 .lr ≠ base + word (4*i.val)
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
  | step {s t : State} {es : List Observation} (i : Fin 34)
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

def events (b : Word) (s : State) (q : Request) : List Observation := route q
  [(b,[.read ((ptr s)+24) 8]), (b+4,[])]
  [(b+8,[]), (b+12,[])]
  [(b+16,[])]
  [(b+20,[.read ((ptr s)+32) 8]), (b+24,[]), (b+28,[])]
  [(b+32,[]), (b+36,[])]
  [(b+40,[]), (b+44,[])]
  [(b+48,[])]
  [(b+52,[.read ((arg s)) 8]), (b+56,[.read ((arg s)+8) 8]), (b+60,[.read ((arg s)+16) 8]), (b+64,[]), (b+68,[]), (b+72,[]), (b+76,[])]
  [(b+80,[]), (b+84,[]), (b+88,[.read ((input s)) 8]), (b+92,[]), (b+96,[]), (b+100,[.write ((arg s)+16) 8]), (b+104,[.write ((dest (arg s) q)) 8]), (b+108,[.write ((dest (arg s) q)+8) 8]), (b+112,[.write ((dest (arg s) q)+16) 8])]
  [(b+116,[.write ((ptr s)+24) 8])]
  [(b+120,[]), (b+124,[])]
  [(b+128,[]), (b+132,[])]

def Run (b : Word) (s t : State) (q : Request) :=
  Segment b s (events b s q) t

end Libp2p.StreamRemoteFin.ARM64
