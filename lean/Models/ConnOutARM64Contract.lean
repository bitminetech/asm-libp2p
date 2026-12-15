import Models.ConnOutARM64
import Requirements.MsPutARM64Equal
import Requirements.NoiseOutARM64Equal

namespace Libp2p.ConnOut.ARM64
open Arm64
open MsPut.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)

def frame (s : State) := s.sp - 176#64
def spills (s : State) :=
  (s.mem.write64 (frame s) (s.readReg64 .x29)).write64 (frame s + 8) (s.readReg64 .lr)
def saved (s : State) := (spills s).write64 (frame s + 16) (s.readReg64 .x0)
def stage (s : State) (q : Request) :=
  MsPut.referenceLayout Memory.write8 Memory.write64 (frame s+32) q.message (saved s)
def booked (s : State) (q : Request) :=
  book Memory.write64 (s.readReg64 .x0) q (stage s q) (some (frame s+24))
def expected (s : State) (q : Request) :=
  reference Memory.write64 Memory.write8 (s.readReg64 .x0) q (stage s q) (some (frame s+24))

def stackByte (s : State) := Contains (frame s) 176
def connByte (s : State) := Contains (s.readReg64 .x0) 1680
def updates (s : State) (q : Request) (a : Word) :=
  let c := s.readReg64 .x0
  fits q ∧ (Contains (c+152) 8 a ∨ (q.transport = false ∧ Contains (c+1624) 8 a) ∨
    Contains (dest c q) q.message.total a)
def changed (s : State) (q : Request) (a : Word) := stackByte s a ∨ updates s q a

def Protected (base : Word) (s : State) (q : Request) (a : Word) :=
  ¬Contains base 104 a ∧ ¬Contains (base-1568) 92 a ∧ ¬Contains (base-14656) 68 a ∧
  ¬Contains (s.readReg64 .x2) 16 a ∧ ¬Contains (s.readReg64 .x1) q.message.span a ∧
  ¬Contains (s.readReg64 .lr) 4 a

structure CallBoundary (base : Word) (s : State) (q : Request) : Prop where
  code : HasImage base s.mem
  ms : MsPut.ARM64.HasImage (base-1568) s.mem
  noise : NoiseOut.ARM64.HasImage (base-14656) s.mem
  lower : 14656 ≤ base.toNat
  upper : base.toNat + 104 ≤ 2^64
  start : s.pc = base
  running : s.status = .Running
  valid : Valid q
  data : Inputs s.mem.read64 s.mem.read8 (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2) q
  connSpan : (s.readReg64 .x0).toNat + 1680 ≤ 2^64
  connAlign : (s.readReg64 .x0).toNat % 8 = 0
  sourceSpan : (s.readReg64 .x1).toNat + q.message.span ≤ 2^64
  sourceAlign : (s.readReg64 .x1).toNat % 8 = 0
  sliceSpan : (s.readReg64 .x2).toNat + 16 ≤ 2^64
  sliceAlign : (s.readReg64 .x2).toNat % 8 = 0
  stackAlignment : s.sp.toNat % 16 = 0
  space : 176 ≤ s.sp.toNat
  rw : ∀ a n, (∀ j : Fin n, stackByte s (address a j.val) ∨ connByte s (address a j.val)) →
    s.mem.canRead a n = true ∧ s.mem.canWrite a n = true
  header : s.mem.canRead (s.readReg64 .x2) 8 = true ∧ s.mem.canRead (s.readReg64 .x2+8) 8 = true
  body : ∀ i < q.message.count,
    s.mem.canRead (address (MsPut.source (s.readReg64 .x1) q.message) i) 1 = true
  separate : ∀ a, stackByte s a ∨ connByte s a → Protected base s q a
  privateStack : ∀ a, stackByte s a → ¬connByte s a
  returnOutside : ∀ a, Contains (s.readReg64 .lr) 4 a →
    ¬Contains base 104 a ∧ ¬Contains (base-1568) 92 a ∧ ¬Contains (base-14656) 68 a
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0

def accesses (s : State) (i : Instr) : List Access :=
  match i with
  | .stp .W64 _ _ mode =>
    let a := (evalAddrMode s mode).1
    [.write a 8, .write (a+8) 8]
  | _ => MsPut.ARM64.accesses s i

def grant (s : State) (i : Instr) : Prop :=
  match i with
  | .stp .W64 _ _ mode =>
    let a := (evalAddrMode s mode).1
    s.spAligned = true ∧ s.mem.canWrite a 8 = true ∧ s.mem.canWrite (a+8) 8 = true
  | .ldp .W64 false _ _ _ => s.spAligned = true ∧ MsPut.ARM64.permitted s i
  | _ => MsPut.ARM64.permitted s i

inductive Segment (b : Word) : State → List Observation → State → Prop
  | stop (s) : Segment b s [] s
  | step {s t : State} {es : List Observation} (i : Fin 26)
      (pc : s.pc = b + BitVec.ofNat 64 (4*i.val))
      (live : s.status = .Running)
      (fetched : (program b).fetchMem s.mem s.pc = some instructions[i.val])
      (permitted : grant s instructions[i.val])
      (rest : Segment b ((program b).evalInst instructions[i.val] s) es t) :
      Segment b s ((s.pc, accesses s instructions[i.val]) :: es) t


def initial (b : Word) (s : State) : List Observation :=
  [(b,[.write (frame s) 8,.write (frame s+8) 8]), (b+4,[]),
   (b+8,[.write (frame s+16) 8]),(b+12,[]),(b+16,[]),(b+20,[])]

def between (b : Word) (s : State) : List Observation :=
  [(b+24,[.read (frame s+16) 8]),(b+28,[]),(b+32,[]),(b+36,[])]

def copying (b src dst : Word) (i : Nat) : Nat → List Observation
  | 0 => [(b+72,[]),(b+76,[])]
  | n+1 => [(b+72,[]),(b+76,[]),(b+80,[.read (address src i) 1]),
      (b+84,[.write (address dst i) 1]),(b+88,[]),(b+92,[])] ++ copying b src dst (i+1) n

def prepare (b : Word) (s : State) : List Observation :=
  [(b+44,[.read (frame s+16) 8]),(b+48,[.read (frame s+24) 8]),(b+52,[]),
   (b+56,[]),(b+60,[]),(b+64,[.read (frame s+32) 8]),(b+68,[])]

def restore (b : Word) (s : State) : List Observation :=
  [(b+96,[.read (frame s) 8,.read (frame s+8) 8]),(b+100,[])]

def afterCall (b : Word) (s : State) (q : Request) : List Observation :=
  [(b+40,[])] ++ (if fits q then prepare b s ++
    copying b (frame s+40) (dest (s.readReg64 .x0) q) 0 q.message.total else []) ++ restore b s

def Run (b : Word) (s t : State) (q : Request) : Prop :=
  ∃ a u c v, Segment b s (initial b s) a ∧ MsPut.ARM64.CallBoundary (b-1568) a q.message ∧
    MsPut.ARM64.Run (b-1568) a u q.message ∧ Segment b u (between b s) c ∧
    NoiseOut.ARM64.Entry (b-14656) c ∧ NoiseOut.ARM64.Run (b-14656) c v ∧
    Segment b v (afterCall b s q) t

def Preserved (s t : State) : Prop :=
  t.pc = s.readReg64 .lr ∧ ambient t = ambient s ∧
  ∀ i : BitVec 5, 16 ≤ i.toNat → t.readReg64 (.gpr i) = s.readReg64 (.gpr i)

def Footprint (s t : State) (q : Request) : Prop :=
  (∀ a, t.mem.perm a = s.mem.perm a) ∧
  ∀ a, ¬ changed s q a → t.mem.cells a = s.mem.cells a

end Libp2p.ConnOut.ARM64
