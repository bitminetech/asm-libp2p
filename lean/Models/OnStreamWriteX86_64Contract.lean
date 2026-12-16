import Requirements.AppStreamX86_64Equal
import Requirements.StreamQueueX86_64Equal
import Requirements.StreamAbortX86_64Equal
import Models.OnStreamWriteX86_64
import Requirements.OnStreamWrite
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.OnStreamWrite.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)


def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
def write (m : Mem) := m.writeSize .q
def read (m : Mem) := m.readSize .q
abbrev ptr (s : Cpu) := s.regs.rdi
abbrev arg (s : Cpu) := s.regs.rsi
abbrev actions (s : Cpu) := s.regs.rdx
attribute [local instance] AppStream.X86_64.fixedPlacement AppStream.X86_64.fixedStream

def frame (s : Cpu) := s.regs.rsp - 72
def slot (s : Cpu) := frame s-8
def localBytes (s : Cpu) := Region (frame s) 72
def scratch (s : Cpu) (a : Val) := localBytes s a ∨ Region (slot s-128) 136 a
def owned (s : Cpu) (q : Request) (a : Val) :=
  scratch s a ∨ Region (ptr s) q.row.extent a ∨ Region (actions s) q.abort.failure.extent a
def pair (s : Cpu) := write (write s.mem (frame s) (ptr s)) (frame s+8) (arg s)
def saved (s : Cpu) := write (pair s) (frame s+16) (actions s)
def child (s : Cpu) (m : Mem) (pc lr x y : Val) : Cpu :=
  {s with regs := {s.regs with rsp := slot s, rsi := x, rdx := y}, rip := pc, mem := write m (slot s) lr}
def probe (b : Val) (s : Cpu) : Cpu :=
  {child s (saved s) (b+208) (b+32) (arg s+16) (frame s+40) with
    flags := Flags.sub .q s.regs.rsp 72 s.flags}
def checked (b : Val) (s : Cpu) (q : Request) :=
  AppStream.X86_64.finalMemory (b+208) (probe b s) q.row.streams
def marked (b : Val) (s : Cpu) (q : Request) := write (checked b s q) (frame s+48) q.row.handle
def prepared (s : Cpu) (q : Request) (m : Mem) := write (write m (frame s+24) 0) (frame s+32) (count q)
def enqueue (b : Val) (s : Cpu) (q : Request) (m : Mem) :=
  StreamQueue.X86_64.result (b+69664)
    (child s (prepared s q m) (b+69664) (b+121) (frame s+24) (arg s+32)) q.queue
def abort (b : Val) (s : Cpu) (q : Request) (m : Mem) :=
  StreamAbort.X86_64.result (b-2096)
    (child s (write m (frame s+56) 4) (b-2096) (b+154) (frame s+40) (actions s)) q.abort
def queueRights (r : Rights) : TopicGet.Scan.X86_64.Rights := ⟨r.read,r.write,r.execute⟩
def beforeAbort (b : Val) (s : Cpu) (q : Request) :=
  if limit q < total q then marked b s q else enqueue b s q (marked b s q)
def result (b : Val) (s : Cpu) (q : Request) :=
  reference (enqueue b s q) (abort b s q) q
    (if route q = .ignore then checked b s q else marked b s q)

def ChildArgs (s t : Cpu) (m : Mem) (pc lr x y : Val) :=
  t.rip = pc ∧ t.ms = none ∧ ptr t = ptr s ∧ arg t = x ∧ actions t = y ∧
  t.regs.rsp = slot s ∧ t.mem = write m (slot s) lr

def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 37, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

structure Boundary (r : Rights) (b : Val) (s : Cpu) (q : Request) : Prop where
  valid : Valid q
  codeImage : ImageLoaded b s.mem
  extent : 2096 ≤ b.toNat ∧ b.toNat + 70000 ≤ 2^64
  entry : s.rip = b
  live : s.ms = none
  code : CodeRights r b
  alignedStack : s.regs.rsp.toNat % 16 = 8
  stackSpace : 208 ≤ s.regs.rsp.toNat
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  canonicalRet : canonical (ret s) = true
  externalReturn : ∀ off ∈ offsets, b + word off ≠ ret s
  fields : Inputs (read s.mem) (ptr s) (arg s) q
  c126 : canonical (b+126) = true
  c154 : canonical (b+154) = true
  c208 : canonical (b+208) = true
  c69664 : canonical (b+69664) = true
  cAbort : canonical (b-2096) = true
  stack : ∀ i, i+8 ≤ 72 → r.read (frame s+word i) 8 ∧ r.write (frame s+word i) 8
  linkW : r.write (slot s) 8
  returnR : r.read s.regs.rsp 8
  eventSpan : (arg s).toNat + (32 + q.queue.count) ≤ 2^64
  stateSpan : (ptr s).toNat + q.row.extent ≤ 2^64
  actionSpan : (actions s).toNat + q.abort.failure.extent ≤ 2^64
  align : (ptr s).toNat % 8 = 0 ∧ (arg s).toNat % 8 = 0 ∧ (actions s).toNat % 8 = 0
  separate : ∀ a, owned s q a → ¬Region b image.length a ∧
    ¬Region (arg s) (32+q.queue.count) a ∧ ¬Region s.regs.rsp 8 a
  buffers : ∀ a, Region (ptr s) q.row.extent a → ¬Region (actions s) q.abort.failure.extent a
  stackApart : ∀ a, scratch s a → ¬Region (ptr s) q.row.extent a ∧ ¬Region (actions s) q.abort.failure.extent a
  stateWords : ∀ i, i+8 ≤ q.row.extent → read s.mem (ptr s+word i) = q.row.read i
  handleR : r.read (arg s+16) 8
  countR : r.read (arg s+24) 8
  limitR : r.read (ptr s+720) 8
  flagsR : selected q ≠ 0 → r.read (ptr s+word (selected q)+24) 8
  pendingR : Active q → r.read (ptr s+word (selected q)+104) 8
  lookupEntry : AppStream.X86_64.Entry (b+208) (probe b s) q.row.extent q.row.streams
  enqueueEntry : Active q → Fits q → ∀ u,
    ChildArgs s u (prepared s q (marked b s q)) (b+69664) (b+121) (frame s+24) (arg s+32) →
    StreamQueue.X86_64.Boundary (queueRights r) (b+69664) u q.queue
  queueWrites : Active q → Fits q → ∀ a, StreamQueue.Writes (ptr s) (frame s+24) q.queue a →
    Region (ptr s) q.row.extent a ∨ Region (frame s+24) 8 a
  abortEntry : Reject q → ∀ u,
    ChildArgs s u (write (beforeAbort b s q) (frame s+56) 4) (b-2096) (b+154) (frame s+40) (actions s) →
    StreamAbort.X86_64.Boundary r (b-2096) u q.abort

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 7 => some (s.regs.rsp+40,8)
    | 10 => some (s.regs.rsp,8)
    | 11 => some (s.regs.rsp+8,8)
    | 13 => some (s.regs.rax+24,8)
    | 15 => some (s.regs.rsi+16,8)
    | 17 => some (s.regs.rsi+24,8)
    | 18 => some (s.regs.rax+104,8)
    | 20 => some (s.regs.rdi+720,8)
    | 30 => some (s.regs.rsp,8)
    | 32 => some (s.regs.rsp+16,8)
    | 36 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 1 => some (s.regs.rsp,8)
    | 2 => some (s.regs.rsp+8,8)
    | 3 => some (s.regs.rsp+16,8)
    | 6 => some (s.regs.rsp-8,8)
    | 16 => some (s.regs.rsp+48,8)
    | 22 => some (s.regs.rsp+24,8)
    | 23 => some (s.regs.rsp+32,8)
    | 26 => some (s.regs.rsp-8,8)
    | 29 => some (s.regs.rsp+56,8)
    | 33 => some (s.regs.rsp-8,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 37)
      (pc : s.rip = b + BitVec.ofNat 64 offsets[i.val]!)
      (live : s.ms = none)
      (fetched : fetch b s = some instructions[i.val]!)
      (grant : permits r (observationAt s i.val))
      (exec : ∀ j : Fin instructions[i.val]!.len, r.execute (s.rip + BitVec.ofNat 64 j.val) 1)
      (rest : Segment r b (step instructions[i.val]! s) es t) :
      Segment r b s (observationAt s i.val :: es) t

def Kept (s t : Cpu) : Prop :=
  t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧
  t.regs.r13 = s.regs.r13 ∧ t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15 ∧
  t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧ t.xmm = s.xmm ∧ t.mxcsr = s.mxcsr ∧ t.mmx = s.mmx

def Preserved (s t : Cpu) : Prop := Kept s t ∧ t.rip = ret s ∧
  t.regs.rsp = s.regs.rsp + 8 ∧ t.ms = none


def Footprint (s t : Cpu) (q : Request) : Prop :=
  ∀ a, ¬owned s q a → t.mem.read a = s.mem.read a

def event (b : Val) (s : Cpu) (q : Request) (i : Fin 37) : Observation :=
  let read := match i.val with
    | 7 => some (frame s+40,8)
    | 10 => some (frame s,8)
    | 11 => some (frame s+8,8)
    | 13 => some (ptr s+word (selected q)+24,8)
    | 15 => some (arg s+16,8)
    | 17 => some (arg s+24,8)
    | 18 => some (ptr s+word (selected q)+104,8)
    | 20 => some (ptr s+720,8)
    | 30 => some (frame s,8)
    | 32 => some (frame s+16,8)
    | 36 => some (s.regs.rsp,8)
    | _ => none
  let write := match i.val with
    | 1 => some (frame s,8)
    | 2 => some (frame s+8,8)
    | 3 => some (frame s+16,8)
    | 6 => some (slot s,8)
    | 16 => some (frame s+48,8)
    | 22 => some (frame s+24,8)
    | 23 => some (frame s+32,8)
    | 26 => some (slot s,8)
    | 29 => some (frame s+56,8)
    | 33 => some (slot s,8)
    | _ => none
  ⟨b+word offsets[i.val]!,instructions[i.val]!.len,read,write⟩

def startPath : List (Fin 37) := [0,1,2,3,4,5,6]
def selectPath (q : Request) : List (Fin 37) :=
  if selected q = 0 then [7,8,9] else if inactive q ≠ 0 then [7,8,9,10,11,12,13,14]
  else [7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]
def queuePath : List (Fin 37) := [22,23,24,25,26]
def abortPath : List (Fin 37) := [29,30,31,32,33]
def exitPath : List (Fin 37) := [34,35,36]
def Part (r : Rights) (b : Val) (s : Cpu) (q : Request) (is : List (Fin 37)) (u v : Cpu) :=
  Segment r b u (is.map (event b s q)) v

def queueState (b : Word) (s : Cpu) (q : Request) :=
  child s (prepared s q (marked b s q)) (b+69664) (b+121) (frame s+24) (arg s+32)

def abortState (b : Word) (s : Cpu) (q : Request) :=
  child s (write (beforeAbort b s q) (frame s+56) 4)
    (b-2096) (b+154) (frame s+40) (actions s)

def queueTrace (b : Word) (s : Cpu) (q : Request) :=
  StreamQueue.X86_64.events (b+69664) (queueState b s q) q.queue

def abortTrace (b : Word) (s : Cpu) (q : Request) :=
  StreamAbort.X86_64.events (b-2096) (abortState b s q) q.abort

open scoped Classical in
def QueueRun (r : Rights) (b : Word) (s : Cpu) (q : Request) (u v : Cpu) :=
  if Active q ∧ Fits q then ∃ x y, Part r b s q queuePath u x ∧
    StreamQueue.X86_64.Boundary (queueRights r) (b+69664) x q.queue ∧
    StreamQueue.X86_64.events (b+69664) x q.queue = queueTrace b s q ∧
    StreamQueue.X86_64.Run (queueRights r) (b+69664) x y q.queue ∧ Part r b s q [27,28] y v
  else u = v

open scoped Classical in
def AbortRun (r : Rights) (b : Word) (s : Cpu) (q : Request) (u v : Cpu) :=
  if Reject q then ∃ x, Part r b s q abortPath u x ∧
    StreamAbort.X86_64.Boundary r (b-2096) x q.abort ∧
    StreamAbort.X86_64.events (b-2096) x q.abort = abortTrace b s q ∧
    StreamAbort.X86_64.Run r (b-2096) x v q.abort
  else u = v

def Run (r : Rights) (b : Word) (s t : Cpu) (q : Request) :=
  ∃ x y z v, Part r b s q startPath s (probe b s) ∧
    AppStream.X86_64.Run (b+208) (probe b s) q.row.streams x ∧
    Part r b s q (selectPath q) x y ∧ QueueRun r b s q y z ∧ AbortRun r b s q z v ∧ Part r b s q exitPath v t

end Libp2p.OnStreamWrite.X86_64
