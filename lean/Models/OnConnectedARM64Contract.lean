import Models.OnConnectedARM64
import Models.StreamResetARM64Contract
import Requirements.OnConnected
import Requirements.PeerReleaseARM64Equal

namespace Libp2p.OnConnected.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)

abbrev ptr := HeapFree.ARM64.ptr
abbrev arg := HeapFree.ARM64.arg
abbrev input (s : State) := s.readReg64 .x2
def owned (s : State) (q : Request) (a : Word) :=
  commit q ∧ (Contains (record (ptr s) q) 8 a ∨ Contains ((record (ptr s) q)+8) 8 a ∨
    Contains ((record (ptr s) q)+152) 8 a ∨ Contains ((record (ptr s) q)+1624) 8 a ∨
    Contains (dest (record (ptr s) q) q) 28 a)

def result (s : State) (q : Request) := reference Memory.write64 Memory.write8 (ptr s) q s.mem

def booked (s : State) (q : Request) := book Memory.write64 (record (ptr s) q) q s.mem

structure CallBoundary (base : Word) (s : State) (q : Request) : Prop where
  code : HasImage base s.mem
  codeExtent : base.toNat + 160 ≤ 2^64
  start : s.pc = base
  running : s.status = .Running
  valid : Valid q
  stackAlignment : s.sp.toNat % 16 = 0
  fields : Inputs s.mem.read64 s.mem.read8 (ptr s) (arg s) (input s) q
  stateSpan : (ptr s).toNat + extent q ≤ 2^64
  stateAlign : (ptr s).toNat % 8 = 0
  tableSpan : (arg s).toNat + 32 ≤ 2^64
  tableAlign : (arg s).toNat % 8 = 0
  eventSpan : (input s).toNat + 24 ≤ 2^64
  eventAlign : (input s).toNat % 8 = 0
  buffers : ∀ a, Contains (ptr s) (extent q) a → ¬Contains (arg s) 32 a
  borrowed : ∀ a, Contains (input s) 24 a → ¬Contains (ptr s) (extent q) a ∧ ¬Contains (arg s) 32 a
  handle : s.mem.canRead ((input s)+16) 8 = true
  count : s.mem.canRead ((ptr s)+1304) 8 = true
  startField : s.mem.canRead ((ptr s)+1296) 8 = true
  header : inTable q → s.mem.canRead ((record (ptr s) q)) 8 = true
  flags : inTable q → s.mem.canRead ((record (ptr s) q)+8) 8 = true
  used : inTable q → s.mem.canRead ((record (ptr s) q)+152) 8 = true
  headerW : commit q → s.mem.canWrite ((record (ptr s) q)) 8 = true
  flagsW : commit q → s.mem.canWrite ((record (ptr s) q)+8) 8 = true
  usedW : commit q → s.mem.canWrite ((record (ptr s) q)+152) 8 = true
  rawW : commit q → s.mem.canWrite ((record (ptr s) q)+1624) 8 = true
  frameR : ∀ i < 28, s.mem.canRead (address (arg s) i) 1 = true
  frameW : commit q → ∀ i < 28, s.mem.canWrite (address (dest (record (ptr s) q) q) i) 1 = true
  separate : ∀ a, owned s q a → ¬Contains base 160 a ∧ ¬Contains (s.readReg64 .lr) 4 a
  returnOutside : ∀ i : Fin 40, s.readReg64 .lr ≠ base + word (4*i.val)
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
  | step {s t : State} {es : List Observation} (i : Fin 40)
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
  | 0 => [(b+120,[]),(b+124,[])]
  | n+1 => [(b+120,[]),(b+124,[]),(b+128,[.read (address src i) 1]),
      (b+132,[.write (address dst i) 1]),(b+136,[]),(b+140,[])] ++ copying b src dst (i+1) n

def finish (b : Word) (_s : State) : List Observation := [(b+152,[]), (b+156,[])]

def start (b : Word) (s : State) (q : Request) : List Observation :=
  [(b,[.read ((input s)+16) 8]), (b+4,[]), (b+8,[.read ((ptr s)+1304) 8]), (b+12,[]), (b+16,[])] ++
    if inTable q then
      [(b+20,[]), (b+24,[.read ((ptr s)+1296) 8]), (b+28,[]), (b+32,[]), (b+36,[.read ((record (ptr s) q)) 8]), (b+40,[]), (b+44,[]), (b+48,[]), (b+52,[])] ++
      if dialing q then
        [(b+56,[.read ((record (ptr s) q)+8) 8]), (b+60,[])] ++
        if tcp q then
          [(b+64,[.read ((record (ptr s) q)+152) 8]), (b+68,[]), (b+72,[])] ++
          if fits q then [(b+76,[]), (b+80,[.write ((record (ptr s) q)) 8]), (b+84,[]), (b+88,[.write ((record (ptr s) q)+8) 8]), (b+92,[]), (b+96,[.write ((record (ptr s) q)+152) 8]), (b+100,[.write ((record (ptr s) q)+1624) 8]), (b+104,[]), (b+108,[]), (b+112,[]), (b+116,[])]
          else [(b+144,[]), (b+148,[])]
        else finish b s
      else finish b s
    else finish b s

def events (b : Word) (s : State) (q : Request) : List Observation :=
  start b s q ++ if commit q then
    copying b (arg s) (dest (record (ptr s) q) q) 0 28 ++ finish b s else []

def Run (b : Word) (s t : State) (q : Request) :=
  Segment b s (events b s q) t

end Libp2p.OnConnected.ARM64
