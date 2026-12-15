import Models.QFinNotifyARM64Contract
import Models.QFinARM64
import Models.StreamResetARM64Contract
import Requirements.QFin
import Requirements.PeerReleaseARM64Equal

namespace Libp2p.QFin.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)

abbrev ptr := HeapFree.ARM64.ptr
abbrev arg := HeapFree.ARM64.arg
abbrev input (s : State) := s.readReg64 .x2
def owned (s : State) (q : Request) (p : Word) :=
  hit q ∧ (Contains (record (ptr s) q+24) 8 p ∨ Contains ((arg s)+16) 8 p ∨
    (StreamRemoteFin.fits (fin q) ∧
      (Contains (StreamRemoteFin.dest (arg s) (fin q)) 8 p ∨
       Contains (StreamRemoteFin.dest (arg s) (fin q)+8) 8 p ∨
       Contains (StreamRemoteFin.dest (arg s) (fin q)+16) 8 p)))

def result (s : State) (q : Request) := reference Memory.write64 (ptr s) (arg s) q s.mem

def Ready (base : Word) (s t : State) (q : Request) :=
  t.mem = s.mem ∧ t.pc = base+96 ∧ t.status = .Running ∧ t.sp = s.sp ∧
  ptr t = record (ptr s) q ∧ arg t = arg s ∧ input t = token q ∧
  ambient t = ambient s ∧ ∀ i : BitVec 5, 16 ≤ i.toNat → t.readReg64 (.gpr i) = s.readReg64 (.gpr i)

structure CallBoundary (base : Word) (s : State) (q : Request) : Prop where
  code : HasImage base s.mem
  codeExtent : base.toNat + 232 ≤ 2^64
  start : s.pc = base
  running : s.status = .Running
  valid : Valid q
  stackAlignment : s.sp.toNat % 16 = 0
  fields : Inputs s.mem.read64 s.mem.read32 (ptr s) (input s) q
  stateSpan : (ptr s).toNat + q.extent ≤ 2^64
  stateAlign : (ptr s).toNat % 8 = 0
  actionSpan : (arg s).toNat + q.size ≤ 2^64
  actionAlign : (arg s).toNat % 8 = 0
  eventSpan : (input s).toNat + 24 ≤ 2^64
  eventAlign : (input s).toNat % 8 = 0
  buffers : ∀ x, Contains (ptr s) q.extent x → ¬Contains (arg s) q.size x
  borrowed : ∀ x, Contains (input s) 24 x → ¬Contains (ptr s) q.extent x ∧ ¬Contains (arg s) q.size x
  handle : s.mem.canRead ((input s)+16) 8 = true
  count : s.mem.canRead ((ptr s)+1320) 8 = true
  mapField : s.mem.canRead ((ptr s)+1488) 8 = true
  mapIndex : hasKey q → s.mem.canRead (QFin.entry (ptr s) q) 4 = true
  startField : s.mem.canRead ((ptr s)+1312) 8 = true
  header : hasKey q → mapped q → s.mem.canRead (record (ptr s) q) 8 = true
  streamID : hasKey q → mapped q → s.mem.canRead (record (ptr s) q+16) 8 = true
  bodyImage : QFinNotify.ARM64.HasImage (base+96) s.mem
  notify : hit q → ∀ t, Ready base s t q →
    QFinNotify.ARM64.CallBoundary (base+96) t (fin q)
  separate : ∀ a, owned s q a → ¬Contains base 232 a ∧ ¬Contains (s.readReg64 .lr) 4 a
  returnOutside : ∀ i : Fin 24, s.readReg64 .lr ≠ base + word (4*i.val)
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
  | step {s t : State} {es : List Observation} (i : Fin 24)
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

def visits (b : Word) (s : State) (q : Request) : List Observation := route q
  [(b,[.read ((input s)+16) 8]), (b+4,[]), (b+8,[.read ((ptr s)+1320) 8]), (b+12,[]), (b+16,[])]
  [(b+20,[.read ((ptr s)+1488) 8]), (b+24,[]), (b+28,[.read (entry (ptr s) q) 4]), (b+32,[]), (b+36,[])]
  [(b+40,[.read ((ptr s)+1312) 8]), (b+44,[]), (b+48,[]), (b+52,[]), (b+56,[.read (record (ptr s) q) 8]), (b+60,[]), (b+64,[])]
  [(b+68,[.read (record (ptr s) q+16) 8]), (b+72,[]), (b+76,[])]
  [(b+80,[]), (b+84,[])]
  [(b+88,[]), (b+92,[])]

def body (b : Word) (s : State) (q : Request) :=
  QFinNotify.ARM64.events (b+96) (s.writeReg64 .x0 (record (ptr s) q)) (fin q)

def events (b : Word) (s : State) (q : Request) :=
  visits b s q ++ if hit q then body b s q else []

def Run (b : Word) (s t : State) (q : Request) :=
  ∃ u, Segment b s (visits b s q) u ∧
    if hit q then QFinNotify.ARM64.Segment (b+96) u (body b s q) t else t = u

end Libp2p.QFin.ARM64
