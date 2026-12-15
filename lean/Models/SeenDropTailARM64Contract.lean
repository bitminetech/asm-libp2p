import Models.IdxDelARM64Schedule
import Models.SeenDropTailARM64
import Models.StreamResetARM64Contract
import Requirements.SeenDropTail
import Requirements.PeerReleaseARM64Equal

namespace Libp2p.SeenDropTail.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)


abbrev ptr := HeapFree.ARM64.ptr
abbrev arg := HeapFree.ARM64.arg
abbrev input (s : State) := s.readReg64 .x2
abbrev count (s : State) := s.readReg64 .x3
def owned (s : State) (q : Request) (a : Word) :=
  Contains (count s) 8 a ∨ IdxDel.ARM64.owned s q.del a

def result (s : State) (q : Request) :=
  reference q Memory.write32 Memory.write64 (ptr s) (count s) s.mem

structure CallBoundary (base : Word) (s : State) (q : Request) : Prop where
  code : HasImage base s.mem
  body : IdxDel.ARM64.HasImage (base+24) s.mem
  extent : base.toNat + 284 ≤ 2^64
  start : s.pc = base
  running : s.status = .Running
  valid : Valid q
  counter : s.mem.read64 (count s) = word q.used
  aligned : (count s).toNat % 8 = 0
  fits : (count s).toNat + 8 ≤ 2^64
  read : s.mem.canRead (count s) 8 = true
  write : s.mem.canWrite (count s) 8 = true
  stackAlignment : s.sp.toNat % 16 = 0
  separate : Separate q.del (ptr s) (arg s) (input s) (fun a => ¬Contains (count s) 8 a)
  bodyApart : ∀ j < 260, ¬Contains (count s) 8 (base+24+word j)
  apart : ∀ a, owned s q a → ¬Contains base 24 a ∧ ¬Contains (s.readReg64 .lr) 4 a
  outside : ¬Contains base 284 (s.readReg64 .lr)
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  inner : q.used ≠ 0 → IdxDel.ARM64.CallBoundary (base+24) (s.setPC (base+24)) q.del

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
  | step {s t : State} {es : List Observation} (i : Fin 6)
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

def prologue (b : Word) (s : State) (q : Request) : List Observation :=
  (b,[.read (count s) 8]) :: (b+4,[]) ::
    if q.used = 0 then [(b+8,[]),(b+12,[])] else [(b+16,[]),(b+20,[.write (count s) 8])]

def events (b : Word) (s : State) (q : Request) :=
  prologue b s q ++ if q.used = 0 then [] else IdxDel.ARM64.events (b+24) s q.del

def Run (b : Word) (s t : State) (q : Request) :=
  if q.used = 0 then Segment b s (prologue b s q) t else
    ∃ u, Segment b s (prologue b s q) u ∧
      IdxDel.ARM64.Segment (b+24) u (IdxDel.ARM64.events (b+24) s q.del) t

end Libp2p.SeenDropTail.ARM64
