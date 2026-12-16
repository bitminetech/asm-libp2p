import Models.DontwantX86_64
import Models.VarintPutX86_64

namespace Libp2p.Dontwant.X86_64
open X86
open Libp2p.VarintPut.X86_64 (Observation Region Within)

structure Rights where
  read : Val → Nat → Prop
  write : Val → Nat → Prop
  execute : Val → Nat → Prop

def permits (rights : Rights) (s : Cpu) (site : Nat) : Prop :=
  match site with
  | 0 => rights.read (s.regs.rdi + 1176) 8
  | 1 => rights.read s.regs.rdx 8
  | 5 => rights.read (s.regs.rdi + 1480) 8
  | 9 => rights.read (s.regs.r8 + 8) 8
  | 10 => rights.read (s.regs.rdx + 8) 8
  | 12 => rights.read (s.regs.rdi + 1568) 8
  | 13 => rights.read s.regs.r8 8
  | 14 => rights.read (s.regs.rdi + 1184) 8
  | 17 => rights.read (s.regs.rdx + 8) 8
  | 19 => rights.read (s.regs.rsi + s.regs.rcx) 1
  | 20 => rights.read (s.regs.r8 + s.regs.rcx + 16) 1
  | 31 => rights.write s.regs.rdx 8
  | 33 => rights.read s.regs.rsp 8
  | _ => True

structure Branches (base : Val) : Prop where
  absent : canonical (base + 104#64) = true
  next : canonical (base + 95#64) = true
  loop : canonical (base + 33#64) = true
  byte : canonical (base + 69#64) = true
  hit : canonical (base + 109#64) = true
  finish : canonical (base + 115#64) = true

def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 34, ∀ j : Fin instructions[i.val]!.len,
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
  query : s.regs.rsi.toNat + 32 ≤ 2^64
  job : s.regs.rdi.toNat + q.extent ≤ 2^64
  output : s.regs.rdx.toNat + 16 ≤ 2^64
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  alignedQuery : s.regs.rsi.toNat % 8 = 0
  alignedJob : s.regs.rdi.toNat % 8 = 0
  alignedOutput : s.regs.rdx.toNat % 8 = 0
  alignedStack : s.regs.rsp.toNat % 16 = 8
  data : DataAt (s.mem.readSize .q) s.mem.read s.regs.rdi s.regs.rsi s.regs.rdx q
  header : ∀ j ∈ [1176,1480,1568,1184], rights.read (s.regs.rdi + j) 8
  args : rights.read s.regs.rdx 8 ∧ rights.read (s.regs.rdx+8) 8
  input : ∀ j < q.count, rights.read (proposal s.regs.rsi q + BitVec.ofNat 64 j) 1
  row : ∀ i < q.entries.length, let p := record s.regs.rdi q i
    rights.read p 8 ∧ rights.read (p+8) 8 ∧ ∀ j < 32, rights.read (p + 16 + BitVec.ofNat 64 j) 1
  readReturn : rights.read s.regs.rsp 8
  write : rights.write s.regs.rdx 8
  canonicalRet : canonical (s.mem.readSize .q s.regs.rsp) = true
  externalReturn : ∀ off ∈ offsets, base + BitVec.ofNat 64 off ≠ s.mem.readSize .q s.regs.rsp
  separate : ∀ a, Region s.regs.rdx 16 a →
    ¬Region base image.length a ∧ ¬Region s.regs.rsi 32 a ∧
      ¬Region s.regs.rdi q.extent a ∧ ¬Region s.regs.rsp 8 a

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let reg := s.regs
  let read := match i with
    | 0 => some ((reg.rdi + 1176), 8)
    | 1 => some (reg.rdx, 8)
    | 5 => some ((reg.rdi + 1480), 8)
    | 9 => some ((reg.r8 + 8), 8)
    | 10 => some ((reg.rdx + 8), 8)
    | 12 => some ((reg.rdi + 1568), 8)
    | 13 => some (reg.r8, 8)
    | 14 => some ((reg.rdi + 1184), 8)
    | 17 => some ((reg.rdx + 8), 8)
    | 19 => some ((reg.rsi + reg.rcx), 1)
    | 20 => some ((reg.r8 + reg.rcx + 16), 1)
    | 33 => some (reg.rsp, 8)
    | _ => none
  let write := match i with
    | 31 => some (reg.rdx, 8)
    | _ => none
  ⟨s.rip, instructions[i]!.len, read, write⟩

def plain (base : Val) (off len : Nat) : Observation :=
  ⟨base + BitVec.ofNat 64 off, len, none, none⟩

def headerTrace (b state p : Val) : List Observation :=
  [⟨b+0,7,some (state + 1176,8),none⟩,⟨b+7,3,some (p,8),none⟩,plain b 10 4,plain b 14 5,plain b 19 4,⟨b+23,7,some (state + 1480,8),none⟩,plain b 30 3]

def byteTrace (b p l r : Val) (xs ys : Bytes) : List Observation :=
  comparePath [⟨b+69,4,some (p + 8,8),none⟩,plain b 73 2]
    (fun l r => [⟨b+75,4,some (l,1),none⟩,⟨b+79,6,some (r,1),none⟩,plain b 85 3,plain b 88 2])
    [plain b 90 3,plain b 93 2] l r xs ys

def loopTrace (b state query p : Val) (q : Request) (start : Nat) (rows : List Entry) : List Observation :=
  scan q query [plain b 33 3,plain b 36 2,plain b 104 3,plain b 107 2]
    (fun i => [plain b 33 3,plain b 36 2,⟨b+38,4,some (record state q i + 8,8),none⟩,⟨b+42,4,some (p + 8,8),none⟩,plain b 46 2])
    (fun i => [⟨b+48,7,some (state + 1568,8),none⟩,⟨b+55,3,some (record state q i,8),none⟩,⟨b+58,7,some (state + 1184,8),none⟩,plain b 65 2])
    [plain b 67 2] [⟨b+69,4,some (p + 8,8),none⟩,plain b 73 2]
    (fun l r => [⟨b+75,4,some (l,1),none⟩,⟨b+79,6,some (r,1),none⟩,plain b 85 3,plain b 88 2])
    [plain b 90 3,plain b 93 2] [plain b 95 4,plain b 99 3,plain b 102 2] [plain b 109 6]
    (record state q) start rows

def exitTrace (b p stack : Val) : List Observation :=
  [⟨b+115,3,none,some (p,8)⟩,plain b 118 2,⟨b+120,1,some (stack,8),none⟩]

def publicTrace (b state query out stack : Val) (q : Request) : List Observation :=
  headerTrace b state out ++
    loopTrace b state query out q 0 q.entries ++
    exitTrace b out stack

/-- Actual fetch and retirement up to the first normal return. -/
inductive FirstReturn (rights : Rights) (base stop : Val) : Cpu → List Observation → Cpu → Prop
  | done (s : Cpu) (returned : s.rip = stop) : FirstReturn rights base stop s [] s
  | next {s final : Cpu} {trace : List Observation} (i : Fin 34)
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
      {events : List Observation} (i : Fin 34)
      (before : t = applyWrites s first) (running : t.ms = none) (notReturned : t.rip ≠ stop)
      (fetched : fetch base t = some instructions[i.val]!)
      (grant : permits rights t i.val)
      (exec : ∀ j : Fin instructions[i.val]!.len, rights.execute (t.rip + BitVec.ofNat 64 j.val) 1)
      (rest : Scheduled rights base stop later events (step instructions[i.val]! t) final) :
      Scheduled rights base stop (first :: later) (observationAt t i.val :: events) s final

end Libp2p.Dontwant.X86_64
