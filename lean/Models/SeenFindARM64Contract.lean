import Models.SeenFindARM64
import Requirements.IdxFindARM64Equal

namespace Libp2p.SeenFind.ARM64
open Arm64
open IdxFind (Request DataAt cell record proposal SameLayout Word)
open IdxFind.ARM64 (Contains Access Observation)
open VarintLength.ARM64 (ambient)

def frame (s : State) := s.sp - 32#64

def spills (s : State) :=
  let p := frame s
  (((s.mem.write64 p (s.readReg64 .x29)).write64 (p+8) (s.readReg64 .lr)).write64
    (p+16) (s.readReg64 .x1)).write64 (p+24) (s.readReg64 .x2)

def expected (s : State) (q : Request) :=
  let out := s.readReg64 .x2
  ((spills s).write64 out (IdxFind.reference q)).write64 out (reference q)

structure CallBoundary (base : Word) (s : State) (q : Request) : Prop where
  code : HasImage base s.mem
  codeExtent : base.toNat + 56 ≤ 2^64
  start : s.pc = base
  running : s.status = .Running
  valid : Valid .seen q
  data : DataAt s.mem.read64 s.mem.read32 s.mem.read8 (s.readReg64 .x0) (s.readReg64 .x1) q
  header : ∀ j < 6, s.mem.canRead (s.readReg64 .x1 + BitVec.ofNat 64 (j * 8)) 8 = true
  slot : ∀ i, s.mem.canRead (cell (s.readReg64 .x0) q i) 4 = true
  input : ∀ j < q.count, s.mem.canRead (proposal (s.readReg64 .x1) q + BitVec.ofNat 64 j) 1 = true
  row : ∀ i < q.entries.length, let p := record (s.readReg64 .x0) q i
    s.mem.canRead p 8 = true ∧ ∀ j < 32, s.mem.canRead (p + 8 + BitVec.ofNat 64 j) 1 = true
  write : s.mem.canWrite (s.readReg64 .x2) 8 = true
  requestSpan : (s.readReg64 .x0).toNat + q.extent ≤ 2^64
  requestAlignment : (s.readReg64 .x0).toNat % 8 = 0
  sourceSpan : (s.readReg64 .x1).toNat + 80 ≤ 2^64
  sourceAlignment : (s.readReg64 .x1).toNat % 8 = 0
  outputSpan : (s.readReg64 .x2).toNat + 8 ≤ 2^64
  outputAlignment : (s.readReg64 .x2).toNat % 8 = 0
  stackAlignment : s.sp.toNat % 16 = 0
  separate : ∀ a, Contains (s.readReg64 .x2) 8 a →
    ¬Contains base 56 a ∧ ¬Contains (base - 144) 144 a ∧ ¬Contains (s.readReg64 .x1) 80 a ∧
      ¬Contains (s.readReg64 .x0) q.extent a ∧ ¬Contains (s.readReg64 .lr) 4 a
  returnOutside : ∀ i : Fin 14, s.readReg64 .lr ≠ base + BitVec.ofNat 64 (4 * i.val)
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0

  leaf : IdxFind.ARM64.HasImage (base - 144) s.mem
  lower : 144 ≤ base.toNat
  externalLeaf : ∀ i : Fin 36, s.readReg64 .lr ≠ base - 144 + BitVec.ofNat 64 (4*i.val)
  space : 32 ≤ s.sp.toNat
  resultReadable : s.mem.canRead (s.readReg64 .x2) 8 = true
  stack : ∀ i < 4, let a := frame s + BitVec.ofNat 64 (8*i)
    s.mem.canRead a 8 = true ∧ s.mem.canWrite a 8 = true
  privateStack : ∀ a, Contains (frame s) 32 a →
    ¬Contains base 56 a ∧ ¬Contains (base - 144) 144 a ∧
    ¬Contains (s.readReg64 .x0) q.extent a ∧ ¬Contains (s.readReg64 .x1) 80 a ∧
    ¬Contains (s.readReg64 .x2) 8 a ∧ ¬Contains (s.readReg64 .lr) 4 a

def accesses (s : State) (i : Instr) : List Access :=
  match i with
  | .stp .W64 _ _ mode =>
    let a := (evalAddrMode s mode).1
    [.write a 8, .write (a+8) 8]
  | _ => IdxFind.ARM64.accesses s i

def grant (s : State) (i : Instr) : Prop :=
  match i with
  | .stp .W64 _ _ mode =>
    let a := (evalAddrMode s mode).1
    s.spAligned = true ∧ s.mem.canWrite a 8 = true ∧ s.mem.canWrite (a+8) 8 = true
  | .ldp .W64 false _ _ _ => s.spAligned = true ∧ IdxFind.ARM64.permitted s i
  | _ => IdxFind.ARM64.permitted s i

inductive Segment (b : Word) : State → List Observation → State → Prop
  | stop (s) : Segment b s [] s
  | step {s t : State} {es : List Observation} (i : Fin 14)
      (pc : s.pc = b + BitVec.ofNat 64 (4*i.val))
      (live : s.status = .Running)
      (fetched : (program b).fetchMem s.mem s.pc = some instructions[i.val])
      (permitted : grant s instructions[i.val])
      (rest : Segment b ((program b).evalInst instructions[i.val] s) es t) :
      Segment b s ((s.pc, accesses s instructions[i.val]) :: es) t

def before (b sp : Word) : List Observation :=
  [(b,[.write sp 8,.write (sp+8) 8]),(b+4,[]),
   (b+8,[.write (sp+16) 8,.write (sp+24) 8]),(b+12,[])]

def afterCall (b sp query out : Word) : List Observation :=
  [(b+16,[.read (sp+16) 8,.read (sp+24) 8]),(b+20,[.read out 8]),
   (b+24,[.read (query+16) 8]),(b+28,[.read (query+24) 8]),(b+32,[]),
   (b+36,[]),(b+40,[]),(b+44,[.write out 8]),(b+48,[.read sp 8,.read (sp+8) 8]),(b+52,[])]

def events (b : Word) (s : State) (q : Request) :=
  before b (frame s) ++ IdxFind.ARM64.events (b-144) s q ++
    afterCall b (frame s) (s.readReg64 .x1) (s.readReg64 .x2)

def Run (b : Word) (s t : State) (q : Request) : Prop :=
  ∃ u v, Segment b s (before b (frame s)) u ∧
    IdxFind.ARM64.CallBoundary (b-144) u q ∧ u.readReg64 .lr = b+16 ∧
    IdxFind.ARM64.ObservedRun (b-144) u (IdxFind.ARM64.events (b-144) s q) v ∧
    v.pc = b+16 ∧ Segment b v (afterCall b (frame s) (s.readReg64 .x1) (s.readReg64 .x2)) t

def Preserved (s t : State) : Prop :=
  t.pc = s.readReg64 .lr ∧ ambient t = ambient s ∧
  ∀ i : BitVec 5, 16 ≤ i.toNat → t.readReg64 (.gpr i) = s.readReg64 (.gpr i)

def Footprint (s t : State) : Prop :=
  (∀ a, t.mem.perm a = s.mem.perm a) ∧
  ∀ a, ¬Contains (frame s) 32 a → ¬Contains (s.readReg64 .x2) 8 a → t.mem.cells a = s.mem.cells a

end Libp2p.SeenFind.ARM64
