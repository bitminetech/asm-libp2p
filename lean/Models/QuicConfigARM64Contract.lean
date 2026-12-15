import Models.QuicConfigARM64
import Models.StreamResetARM64Contract
import Requirements.QuicConfig
import Requirements.PeerReleaseARM64Equal

namespace Libp2p.QuicConfig.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)


abbrev ptr := HeapFree.ARM64.ptr
abbrev arg := HeapFree.ARM64.arg
def owned (s : State) (_q : Request) (a : Word) := Contains (arg s) 192 a

def result (s : State) (q : Request) := reference Memory.write64 (arg s) q s.mem

structure CallBoundary (base : Word) (s : State) (q : Request) : Prop where
  code : HasImage base s.mem
  codeExtent : base.toNat + 192 ≤ 2^64
  start : s.pc = base
  running : s.status = .Running
  valid : Valid q
  stackAlignment : s.sp.toNat % 16 = 0
  fields : Inputs s.mem.read64 (ptr s) q
  cfgSpan : (ptr s).toNat + 776 ≤ 2^64
  cfgAlign : (ptr s).toNat % 8 = 0
  outSpan : (arg s).toNat + 192 ≤ 2^64
  outAlign : (arg s).toNat % 8 = 0
  buffers : ∀ a, Contains (ptr s) 776 a → ¬owned s q a
  read : ∀ i : Nat, i % 8 = 0 → i < 776 → s.mem.canRead ((ptr s)+word i) 8 = true
  write : ∀ j : Nat, j < 24 → s.mem.canWrite ((arg s)+word (8*j)) 8 = true
  separate : ∀ a, owned s q a → ¬Contains base 192 a ∧ ¬Contains (s.readReg64 .lr) 4 a
  returnOutside : ∀ i : Fin 48, s.readReg64 .lr ≠ base + word (4*i.val)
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
  | step {s t : State} {es : List Observation} (i : Fin 48)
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

def events (b : Word) (s : State) : List Observation :=
  [(b,[]),
   (b+4,[.write ((arg s)+0) 8]),
   (b+8,[]),
   (b+12,[.write ((arg s)+8) 8]),
   (b+16,[.read ((ptr s)+8) 8]),
   (b+20,[.write ((arg s)+16) 8]),
   (b+24,[.read ((ptr s)+16) 8]),
   (b+28,[.write ((arg s)+24) 8]),
   (b+32,[.read ((ptr s)+24) 8]),
   (b+36,[.write ((arg s)+32) 8]),
   (b+40,[.read ((ptr s)+32) 8]),
   (b+44,[.write ((arg s)+40) 8]),
   (b+48,[.read ((ptr s)+40) 8]),
   (b+52,[.write ((arg s)+48) 8]),
   (b+56,[.read ((ptr s)+88) 8]),
   (b+60,[.write ((arg s)+56) 8]),
   (b+64,[.read ((ptr s)+96) 8]),
   (b+68,[.write ((arg s)+64) 8]),
   (b+72,[.read ((ptr s)+712) 8]),
   (b+76,[.write ((arg s)+72) 8]),
   (b+80,[.read ((ptr s)+720) 8]),
   (b+84,[.write ((arg s)+80) 8]),
   (b+88,[.read ((ptr s)+184) 8]),
   (b+92,[.write ((arg s)+88) 8]),
   (b+96,[.read ((ptr s)+728) 8]),
   (b+100,[.write ((arg s)+96) 8]),
   (b+104,[.read ((ptr s)+736) 8]),
   (b+108,[.write ((arg s)+104) 8]),
   (b+112,[.read ((ptr s)+744) 8]),
   (b+116,[.write ((arg s)+112) 8]),
   (b+120,[.read ((ptr s)+752) 8]),
   (b+124,[.write ((arg s)+120) 8]),
   (b+128,[.read ((ptr s)+768) 8]),
   (b+132,[]),
   (b+136,[.write ((arg s)+128) 8]),
   (b+140,[.read ((ptr s)+704) 8]),
   (b+144,[]),
   (b+148,[]),
   (b+152,[.write ((arg s)+136) 8]),
   (b+156,[.read ((ptr s)+760) 8]),
   (b+160,[.write ((arg s)+144) 8]),
   (b+164,[.write ((arg s)+152) 8]),
   (b+168,[.write ((arg s)+160) 8]),
   (b+172,[.write ((arg s)+168) 8]),
   (b+176,[.write ((arg s)+176) 8]),
   (b+180,[.write ((arg s)+184) 8]),
   (b+184,[]),
   (b+188,[])]

def Run (b : Word) (s t : State) (_q : Request) :=
  Segment b s (events b s) t

end Libp2p.QuicConfig.ARM64
