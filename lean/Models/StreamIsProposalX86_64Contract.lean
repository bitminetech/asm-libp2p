import Models.StreamIsProposalX86_64
import Models.VarintPutX86_64

namespace Libp2p.StreamIsProposal.X86_64
open X86
open Libp2p.VarintPut.X86_64 (Observation Region Within)

structure Rights where
  read : Val → Nat → Prop
  write : Val → Nat → Prop
  execute : Val → Nat → Prop

def permits (rights : Rights) (s : Cpu) (site : Nat) : Prop :=
  match site with
  | 1 => rights.read s.regs.rsi 8
  | 2 => rights.read (s.regs.rsi + 8) 8
  | 7 => rights.read s.regs.r8 8
  | 12 => rights.read (s.regs.rsi + s.regs.rcx) 1
  | 13 => rights.read (s.regs.r8 + s.regs.rcx + 8) 1
  | 21 => rights.read s.regs.rsp 8
  | 19 => rights.write s.regs.rdx 8
  | _ => True

structure Branches (base : Val) : Prop where
  absent : canonical (base + 58#64) = true
  byte : canonical (base + 33#64) = true
  finish : canonical (base + 60#64) = true

def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 22, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

structure Boundary (rights : Rights) (base : Val) (s : Cpu)
    (q : Request) : Prop where
  valid : Valid q
  codeImage : ImageLoaded base s.mem
  entry : s.rip = base
  live : s.ms = none
  code : CodeRights rights base
  branches : Branches base
  upper : base.toNat + image.length ≤ 2^64
  query : s.regs.rsi.toNat + 152 ≤ 2^64
  job : s.regs.rdi.toNat + q.extent ≤ 2^64
  output : s.regs.rdx.toNat + 8 ≤ 2^64
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  alignedQuery : s.regs.rsi.toNat % 8 = 0
  alignedJob : s.regs.rdi.toNat % 8 = 0
  alignedOutput : s.regs.rdx.toNat % 8 = 0
  alignedStack : s.regs.rsp.toNat % 16 = 8
  data : DataAt (s.mem.readSize .q) s.mem.read s.regs.rdi s.regs.rsi q
  length : rights.read s.regs.rdi 8
  head : rights.read s.regs.rsi 8
  skip : rights.read (s.regs.rsi + 8) 8
  input : ∀ j < q.count, rights.read (proposal s.regs.rsi q + BitVec.ofNat 64 j) 1
  row : ∀ j < q.entry.length, rights.read (s.regs.rdi + 8 + BitVec.ofNat 64 j) 1
  readReturn : rights.read s.regs.rsp 8
  write : rights.write s.regs.rdx 8
  canonicalRet : canonical (s.mem.readSize .q s.regs.rsp) = true
  externalReturn : ∀ off ∈ offsets, base + BitVec.ofNat 64 off ≠ s.mem.readSize .q s.regs.rsp
  separate : ∀ a, Region s.regs.rdx 8 a →
    ¬Region base image.length a ∧ ¬Region s.regs.rsi 152 a ∧
      ¬Region s.regs.rdi q.extent a ∧ ¬Region s.regs.rsp 8 a

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let reg := s.regs
  let read := match i with
    | 1 => some (reg.rsi, 8)
    | 2 => some ((reg.rsi + 8), 8)
    | 7 => some (reg.r8, 8)
    | 12 => some ((reg.rsi + reg.rcx), 1)
    | 13 => some ((reg.r8 + reg.rcx + 8), 1)
    | 21 => some (reg.rsp, 8)
    | _ => none
  let write := match i with
    | 19 => some (reg.rdx, 8)
    | _ => none
  ⟨s.rip, instructions[i]!.len, read, write⟩

def plain (base : Val) (off len : Nat) : Observation :=
  ⟨base + BitVec.ofNat 64 off, len, none, none⟩

def headerTrace (b s p : Val) : List Observation :=
  [plain b 0 3,⟨b+3,3,some (p,8),none⟩,⟨b+6,4,some (p+8,8),none⟩,plain b 10 3,plain b 13 3,
     plain b 16 5,plain b 21 5,⟨b+26,3,some (s,8),none⟩,plain b 29 2]

def byteTrace (b l r : Val) (xs ys : Bytes) : List Observation :=
  comparePath [plain b 33 3,plain b 36 2]
    (fun l r => [⟨b+38,4,some (l,1),none⟩,⟨b+42,6,some (r,1),none⟩,plain b 48 3,plain b 51 2])
    [plain b 53 3,plain b 56 2] l r xs ys

def compareTrace (b data ptr : Val) (q : Request) : List Observation :=
  (if q.entry.length = q.count then [plain b 31 2] ++ byteTrace b data (ptr+8) (name q) q.entry.name else []) ++
    (if q.entry.name = name q then [] else [plain b 58 2])

def exitTrace (b out stack : Val) : List Observation :=
  [⟨b+60,3,none,some (out,8)⟩,plain b 63 2,⟨b+65,1,some (stack,8),none⟩]

def publicTrace (b state query out stack : Val) (q : Request) : List Observation :=
  headerTrace b state query ++
    compareTrace b (proposal query q) state q ++
    exitTrace b out stack

/-- Actual fetch and retirement up to the first normal return. -/
inductive FirstReturn (rights : Rights) (base stop : Val) : Cpu → List Observation → Cpu → Prop
  | done (s : Cpu) (returned : s.rip = stop) : FirstReturn rights base stop s [] s
  | next {s final : Cpu} {trace : List Observation} (i : Fin 22)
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
  t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧ t.xmm = s.xmm ∧ t.mxcsr = s.mxcsr ∧ t.mmx = s.mmx

def applyWrites (s : Cpu) (writes : List Peer) : Cpu :=
  writes.foldl (fun cpu w => {cpu with mem := cpu.mem.write w.1 w.2}) s

inductive Scheduled (rights : Rights) (base stop : Val) :
    List (List Peer) → List Observation → Cpu → Cpu → Prop where
  | done (s : Cpu) (last : List Peer) (returned : s.rip = stop) :
    Scheduled rights base stop [last] [] s (applyWrites s last)
  | next {s t final : Cpu} {first : List Peer} {later : List (List Peer)}
      {events : List Observation} (i : Fin 22)
      (before : t = applyWrites s first) (running : t.ms = none) (notReturned : t.rip ≠ stop)
      (fetched : fetch base t = some instructions[i.val]!)
      (grant : permits rights t i.val)
      (exec : ∀ j : Fin instructions[i.val]!.len, rights.execute (t.rip + BitVec.ofNat 64 j.val) 1)
      (rest : Scheduled rights base stop later events (step instructions[i.val]! t) final) :
      Scheduled rights base stop (first :: later) (observationAt t i.val :: events) s final

end Libp2p.StreamIsProposal.X86_64
