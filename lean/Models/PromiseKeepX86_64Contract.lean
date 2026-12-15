import Models.PromiseKeepX86_64
import Models.VarintPutX86_64

namespace Libp2p.PromiseKeep.X86_64
open X86
open Libp2p.VarintPut.X86_64 (Observation Region Within)

structure Rights where
  read : Val → Nat → Prop
  write : Val → Nat → Prop
  execute : Val → Nat → Prop

def permits (rights : Rights) (s : Cpu) (site : Nat) : Prop :=
  match site with
  | 2 => rights.read s.regs.rdi 8
  | 5 => rights.read s.regs.rsi 8
  | 8 => rights.read (s.regs.rsi + 16) 8
  | 15 => rights.read (s.regs.rdi + s.regs.r9 + 8) 1
  | 16 => rights.read (s.regs.rsi + s.regs.r9 + 24) 1
  | 23 => rights.write s.regs.rsi 8
  | 28 => rights.read s.regs.rsp 8
  | _ => True

structure Branches (base : Val) : Prop where
  loop : canonical (base + 15#64) = true
  bytes : canonical (base + 50#64) = true
  finishBytes : canonical (base + 79#64) = true
  advance : canonical (base + 88#64) = true
  finish : canonical (base + 98#64) = true

def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 29, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

def owned (s : Cpu) (_q : Request) (a : Val) : Prop :=
  Region s.regs.rsi tableBytes a

structure Boundary (rights : Rights) (base : Val) (s : Cpu)
    (q : Request) : Prop where
  valid : Valid q
  codeImage : ImageLoaded base s.mem
  entry : s.rip = base
  live : s.ms = none
  code : CodeRights rights base
  branches : Branches base
  upper : base.toNat + image.length ≤ 2^64
  job : s.regs.rdi.toNat + 40 ≤ 2^64
  output : s.regs.rsi.toNat + tableBytes ≤ 2^64
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  alignedJob : s.regs.rdi.toNat % 8 = 0
  alignedOutput : s.regs.rsi.toNat % 8 = 0
  alignedStack : s.regs.rsp.toNat % 16 = 8
  fields : Fields (s.mem.readSize .q) s.mem.read s.regs.rdi q
  table : Table (s.mem.readSize .q) s.mem.read q s.regs.rsi q.entries
  readInput : rights.read s.regs.rdi 8
  readByte : ∀ i < q.count, rights.read (s.regs.rdi + BitVec.ofNat 64 i + 8) 1
  readRow : ∀ p, InTable s.regs.rsi p → rights.read p 8
  readLength : ∀ p, InTable s.regs.rsi p → rights.read (p+16) 8
  readID : ∀ p, InTable s.regs.rsi p → ∀ i < q.count, rights.read (p + BitVec.ofNat 64 i + 24) 1
  readReturn : rights.read s.regs.rsp 8
  write : ∀ p, InTable s.regs.rsi p → rights.write p 8
  canonicalRet : canonical (s.mem.readSize .q s.regs.rsp) = true
  externalReturn : ∀ off ∈ offsets, base + BitVec.ofNat 64 off ≠ s.mem.readSize .q s.regs.rsp
  separate : ∀ a, owned s q a →
    ¬Region base image.length a ∧ ¬Region s.regs.rdi 40 a ∧ ¬Region s.regs.rsp 8 a

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let reg := s.regs
  let read := match i with
    | 2 => some (reg.rdi, 8)
    | 5 => some (reg.rsi, 8)
    | 8 => some ((reg.rsi + 16), 8)
    | 15 => some ((reg.rdi + reg.r9 + 8), 1)
    | 16 => some ((reg.rsi + reg.r9 + 24), 1)
    | 28 => some (reg.rsp, 8)
    | _ => none
  let write := match i with
    | 23 => some (reg.rsi, 8)
    | _ => none
  ⟨s.rip, instructions[i]!.len, read, write⟩

def plain (base : Val) (off len : Nat) : Observation :=
  ⟨base + BitVec.ofNat 64 off, len, none, none⟩

def byteTrace (b request p : Val) (i n : Nat) : List Observation :=
  compareBytes [plain b 50 3, plain b 53 2]
    (fun i => [plain b 50 3, plain b 53 2, ⟨(b + 55),6,some ((request + BitVec.ofNat 64 i + 8),1),none⟩, ⟨(b + 61),6,some ((p + BitVec.ofNat 64 i + 24),1),none⟩, plain b 67 3, plain b 70 3, plain b 73 4, plain b 77 2]) i n

def finishTrace (b p : Val) (hit : Bool) : List Observation :=
  [plain b 79 4, plain b 83 2] ++ (if hit then [⟨(b + 85),3,none,some (p,8)⟩] else []) ++ [plain b 88 4, plain b 92 4, plain b 96 2]

def visitTrace (b request p : Val) (count : Nat) : Tag → List Observation
  | .vacant => [plain b 15 4, plain b 19 2, ⟨(b + 21),3,some (p,8),none⟩, plain b 24 3, plain b 27 2] ++ [plain b 88 4, plain b 92 4, plain b 96 2]
  | .other => [plain b 15 4, plain b 19 2, ⟨(b + 21),3,some (p,8),none⟩, plain b 24 3, plain b 27 2] ++ [⟨(b + 29),4,some ((p + 16),8),none⟩, plain b 33 3, plain b 36 2] ++ [plain b 88 4, plain b 92 4, plain b 96 2]
  | .checked hit => [plain b 15 4, plain b 19 2, ⟨(b + 21),3,some (p,8),none⟩, plain b 24 3, plain b 27 2] ++ [⟨(b + 29),4,some ((p + 16),8),none⟩, plain b 33 3, plain b 36 2] ++ [plain b 38 6, plain b 44 6] ++
      byteTrace b request p 0 count ++ finishTrace b p hit

def loopTrace (b request row stack : Val) (count : Nat) (tags : List Tag) : List Observation :=
  scan [plain b 15 4, plain b 19 2, plain b 98 2, ⟨(b + 100),1,some (stack,8),none⟩] (fun p => visitTrace b request p count) row tags

def publicTrace (b request row stack : Val) (q : Request) : List Observation :=
  [plain b 0 5, plain b 5 7, ⟨(b + 12),3,some (request,8),none⟩] ++ loopTrace b request row stack q.count (slots q)

/-- Actual fetch and retirement up to the first normal return. -/
inductive FirstReturn (rights : Rights) (base stop : Val) : Cpu → List Observation → Cpu → Prop
  | done (s : Cpu) (returned : s.rip = stop) : FirstReturn rights base stop s [] s
  | next {s final : Cpu} {trace : List Observation} (i : Fin 29)
      (beforeReturn : s.rip ≠ stop)
      (running : s.ms = none)
      (encoded : fetch base s = some instructions[i.val]!)
      (grant : permits rights s i.val)
      (executable : ∀ j : Fin instructions[i.val]!.len, rights.execute (s.rip + BitVec.ofNat 64 j.val) 1)
      (rest : FirstReturn rights base stop (step instructions[i.val]! s) trace final) :
      FirstReturn rights base stop s (observationAt s i.val :: trace) final

abbrev Peer := Val × BitVec 8

def Spares (w : Peer) (o : Observation) : Prop :=
  (∀ a n, o.read = some (a,n) → ∀ i < n, a + BitVec.ofNat 64 i ≠ w.1) ∧
  (∀ a n, o.write = some (a,n) → ∀ i < n, w.1 ≠ a + BitVec.ofNat 64 i)

def SparesImage (base : Val) (w : Peer) : Prop :=
  ∀ i < image.length, base + BitVec.ofNat 64 i ≠ w.1

def Preserved (s t : Cpu) : Prop :=
  t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧
  t.regs.r13 = s.regs.r13 ∧ t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15 ∧
  t.regs.rdi = s.regs.rdi ∧
  t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧ t.xmm = s.xmm ∧ t.mxcsr = s.mxcsr ∧ t.mmx = s.mmx

def applyWrites (s : Cpu) (writes : List Peer) : Cpu :=
  writes.foldl (fun cpu w => {cpu with mem := cpu.mem.write w.1 w.2}) s

inductive Scheduled (rights : Rights) (base stop : Val) :
    List (List Peer) → List Observation → Cpu → Cpu → Prop where
  | done (s : Cpu) (last : List Peer) (returned : s.rip = stop) :
    Scheduled rights base stop [last] [] s (applyWrites s last)
  | next {s t final : Cpu} {first : List Peer} {later : List (List Peer)}
      {events : List Observation} (i : Fin 29)
      (before : t = applyWrites s first) (running : t.ms = none) (notReturned : t.rip ≠ stop)
      (fetched : fetch base t = some instructions[i.val]!)
      (grant : permits rights t i.val)
      (exec : ∀ j : Fin instructions[i.val]!.len, rights.execute (t.rip + BitVec.ofNat 64 j.val) 1)
      (rest : Scheduled rights base stop later events (step instructions[i.val]! t) final) :
      Scheduled rights base stop (first :: later) (observationAt t i.val :: events) s final

end Libp2p.PromiseKeep.X86_64
