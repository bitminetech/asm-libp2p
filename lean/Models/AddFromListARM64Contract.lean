import Models.AddFromListARM64
import Requirements.AddFromList
import Requirements.MeshAddARM64Equal

namespace Libp2p.AddFromList.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open VarintLength.ARM64 (ambient)

abbrev ptr := HeapFree.ARM64.ptr
abbrev input := HeapFree.ARM64.arg
def listPtr (s : State) := s.readReg64 .x2
def frame (s : State) := s.sp - 112
def arg (s : State) := frame s + 48
def localBytes (s : State) := Contains (frame s) 112
def nested (s : State) := ({s with sp := frame s} : State).writeReg64 .x1 (arg s)
def edits (s : State) (q : Request) (x : Word) :=
  ∃ e ∈ q.rows, MeshAdd.ARM64.owned (nested s) e x
def owned (s : State) (q : Request) (x : Word) := localBytes s x ∨ edits s q x

def spills (s : State) :=
  let m := (s.mem.write64 (frame s) (s.readReg64 .x29)).write64 (frame s+8) (s.readReg64 .lr)
  (m.write64 (frame s+16) (ptr s)).write64 (frame s+40) (input s)

def submit (b : Word) (s : State) (x : Entry) (m : Memory) :=
  let t := (((nested s).writeReg64 .x29 (frame s)).writeReg64 .lr (b+76)).setMem m
  MeshAdd.ARM64.result (b-28128) t x
def after (b : Word) (s : State) (a : Word) (x : Entry) (xs : List Entry) (m : Memory) :=
  submit b s x (prepare Memory.write64 (frame s) a x xs m)
def finish (b : Word) (s : State) := reference Memory.write64 (submit b s) (frame s)
def result (b : Word) (s : State) (q : Request) := finish b s (listPtr s) q.rows (spills s)

def RowsAt (b : Word) (s : State) (q : Request) : Word → List Entry → Memory → Prop
  | _, [], _ => True
  | a, x::xs, m =>
    s.mem.canRead a 4 = true ∧ (∀ j < 4, Contains (listPtr s) (4*q.rows.length) (a+word j)) ∧
    (∀ t : State, t.pc = b-28128 → t.status = .Running → t.sp = frame s →
      t.readReg64 .lr = b+76 → t.readReg64 .x29 = frame s →
      ptr t = ptr s → input t = arg s →
      t.mem = prepare Memory.write64 (frame s) a x xs m →
      ambient t = ambient {s with sp := frame s} →
      MeshAdd.ARM64.CallBoundary (b-28128) t x) ∧
    RowsAt b s q (a+4) xs (after b s a x xs m)

structure CallBoundary (b : Word) (s : State) (q : Request) : Prop where
  start : s.pc = b
  running : s.status = .Running
  code : HasImage b s.mem
  extent : 28128 ≤ b.toNat ∧ b.toNat + 104 ≤ 2^64
  valid : Valid q
  stateSpan : (ptr s).toNat + q.size ≤ 2^64
  aligned : (ptr s).toNat % 8 = 0
  requestSpan : (input s).toNat + 24 ≤ 2^64
  requestAlign : (input s).toNat % 8 = 0
  requestRead : ∀ i, i = 0 ∨ i = 8 ∨ i = 16 → s.mem.canRead (input s+word i) 8 = true
  listSpan : (listPtr s).toNat + 4 * q.rows.length ≤ 2^64
  listAlign : (listPtr s).toNat % 4 = 0
  header : Header s.mem.read64 (input s) q
  slots : Peers (fun a => (s.mem.read32 a).zeroExtend 64) (listPtr s) q.rows
  rows : RowsAt b s q (listPtr s) q.rows (spills s)
  stackAlignment : s.sp.toNat % 16 = 0
  stackExtent : 192 ≤ s.sp.toNat
  stack : ∀ i, i+8 ≤ 112 → s.mem.canRead (frame s+word i) 8 = true ∧
    s.mem.canWrite (frame s+word i) 8 = true
  separate : ∀ a, owned s q a → ¬Contains b 104 a ∧
    ¬Contains (s.readReg64 .lr) 4 a ∧ ¬Contains (input s) 24 a ∧ ¬Contains (listPtr s) (4*q.rows.length) a
  reserved : ∀ a, Contains (frame s) 48 a → ¬edits s q a
  outside : ¬Contains b 104 (s.readReg64 .lr)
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
  | step {s t : State} {es : List Observation} (i : Fin 26)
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


def initial (b : Word) (s : State) : List Observation :=
  [(b,[.write (frame s) 8,.write (frame s+8) 8]),(b+4,[]),(b+8,[.write (frame s+16) 8]),
   (b+12,[.write (frame s+40) 8]),(b+16,[.read (input s+8) 8])]

def invoke (b : Word) (s : State) (a : Word) : List Observation :=
  [(b+20,[]),(b+24,[.read a 4]),(b+28,[]),(b+32,[]),(b+36,[.write (frame s+24) 8]),
   (b+40,[.write (frame s+32) 8]),(b+44,[.write (frame s+48) 8]),(b+48,[.read (input s) 8]),
   (b+52,[.write (frame s+56) 8]),(b+56,[.read (input s+16) 8]),(b+60,[.write (frame s+64) 8]),
   (b+64,[.read (frame s+16) 8]),(b+68,[]),(b+72,[])]
def resumeTrace (b : Word) (s : State) : List Observation :=
  [(b+76,[.read (frame s+24) 8]),(b+80,[.read (frame s+32) 8]),
   (b+84,[.read (frame s+40) 8]),(b+88,[])]
def epilogue (b : Word) (s : State) : List Observation :=
  [(b+20,[]),(b+92,[]),(b+96,[.read (frame s) 8,.read (frame s+8) 8]),(b+100,[])]

def schedule (b : Word) (s : State) : Word → List Entry → List Observation
  | _, [] => epilogue b s
  | a, x::xs => invoke b s a ++ MeshAdd.ARM64.events (b-28128) (nested s) x ++
    resumeTrace b s ++ schedule b s (a+4) xs
def events (b : Word) (s : State) (q : Request) :=
  initial b s ++ schedule b s (listPtr s) q.rows

def Loop (b : Word) (s : State) : Word → List Entry → State → State → Prop
  | _, [], t, u => Segment b t (epilogue b s) u
  | a, x::xs, t, u => ∃ v y z, Segment b t (invoke b s a) v ∧
      MeshAdd.ARM64.Run (b-28128) v y x ∧
      MeshAdd.ARM64.events (b-28128) v x = MeshAdd.ARM64.events (b-28128) (nested s) x ∧
      Segment b y (resumeTrace b s) z ∧ Loop b s (a+4) xs z u
def Run (b : Word) (s t : State) (q : Request) :=
  ∃ v, Segment b s (initial b s) v ∧ Loop b s (listPtr s) q.rows v t

end Libp2p.AddFromList.ARM64
