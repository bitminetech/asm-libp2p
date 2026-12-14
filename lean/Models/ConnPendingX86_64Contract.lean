import Models.ConnPendingX86_64
import Models.VarintPutX86_64

namespace Libp2p.ConnPending.X86_64
open X86
open Libp2p.VarintPut.X86_64 (Observation Region Within)

structure Rights where
  read : Val → Nat → Prop
  write : Val → Nat → Prop
  execute : Val → Nat → Prop

def permits (rights : Rights) (s : Cpu) (site : Nat) : Prop :=
  match site with
  | 0 => rights.read (s.regs.rdi+1312) 8
  | 1 => rights.read (s.regs.rsi+1520) 8
  | 3 => rights.read (s.regs.rsi+1496) 8
  | 6 => rights.read (s.regs.rsi+1632) 8
  | 13 => rights.read (s.regs.rdi + s.regs.rax + 24) 8
  | 20 => rights.read (s.regs.rdi + s.regs.rax + 80) 8
  | 23 => rights.read (s.regs.rdi + s.regs.rax + 88) 8
  | 26 => rights.read (s.regs.rsi+8) 8
  | 29 => rights.read (s.regs.rdi + s.regs.rax + 64) 8
  | 32 => rights.read (s.regs.rdi + s.regs.rax + 112) 8
  | 37 => rights.read (s.regs.rsp) 8
  | 35 => rights.write s.regs.rdx 8
  | _ => True

structure Branches (base : Val) : Prop where
  absent : canonical (base + 142#64) = true
  next : canonical (base + 135#64) = true
  loop : canonical (base + 46#64) = true
  finish : canonical (base + 148#64) = true

def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 38, ∀ j : Fin instructions[i.val]!.len,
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
  query : s.regs.rsi.toNat + 1640 ≤ 2^64
  job : s.regs.rdi.toNat + q.extent ≤ 2^64
  output : s.regs.rdx.toNat + 8 ≤ 2^64
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  alignedQuery : s.regs.rsi.toNat % 8 = 0
  alignedJob : s.regs.rdi.toNat % 8 = 0
  alignedOutput : s.regs.rdx.toNat % 8 = 0
  alignedStack : s.regs.rsp.toNat % 16 = 8
  data : DataAt (s.mem.readSize .q) s.regs.rdi s.regs.rsi q
  table : rights.read (s.regs.rdi + 1312) 8
  head : rights.read (s.regs.rsi + 1520#64) 8
  pings : rights.read (s.regs.rsi + 1496#64) 8
  resets : rights.read (s.regs.rsi + 1632#64) 8
  flags : rights.read (s.regs.rsi + 8#64) 8
  row : ∀ e ∈ q.chain, let p := record s.regs.rdi q e
    rights.read (p+24#64) 8 ∧
    rights.read (p+64#64) 8 ∧
    rights.read (p+80#64) 8 ∧
    rights.read (p+88#64) 8 ∧
    rights.read (p+112#64) 8
  readReturn : rights.read s.regs.rsp 8
  write : rights.write s.regs.rdx 8
  canonicalRet : canonical (s.mem.readSize .q s.regs.rsp) = true
  externalReturn : ∀ off ∈ offsets, base + BitVec.ofNat 64 off ≠ s.mem.readSize .q s.regs.rsp
  separate : ∀ a, Region s.regs.rdx 8 a →
    ¬Region base image.length a ∧ ¬Region s.regs.rsi 1640 a ∧
      ¬Region s.regs.rdi q.extent a ∧ ¬Region s.regs.rsp 8 a

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let reg := s.regs
  let read := match i with
    | 0 => some ((reg.rdi+1312), 8)
    | 1 => some ((reg.rsi+1520), 8)
    | 3 => some ((reg.rsi+1496), 8)
    | 6 => some ((reg.rsi+1632), 8)
    | 13 => some ((reg.rdi + reg.rax + 24), 8)
    | 20 => some ((reg.rdi + reg.rax + 80), 8)
    | 23 => some ((reg.rdi + reg.rax + 88), 8)
    | 26 => some ((reg.rsi+8), 8)
    | 29 => some ((reg.rdi + reg.rax + 64), 8)
    | 32 => some ((reg.rdi + reg.rax + 112), 8)
    | 37 => some ((reg.rsp), 8)
    | _ => none
  let write := match i with
    | 35 => some (reg.rdx, 8)
    | _ => none
  ⟨s.rip, instructions[i]!.len, read, write⟩

def plain (base : Val) (off len : Nat) : Observation :=
  ⟨base + BitVec.ofNat 64 off, len, none, none⟩

def startTrace (b state conn : Val) : List Observation :=
  [⟨b,7,some (state+1312,8),none⟩,⟨b+7,7,some (conn+1520,8),none⟩,plain b 14 6,⟨b+20,7,some (conn+1496,8),none⟩,plain b 27 4,plain b 31 2]

def resetTrace (b conn : Val) : List Observation :=
  [⟨b+33,7,some (conn+1632,8),none⟩,plain b 40 4,plain b 44 2]

def setupTrace (_b : Val) : List Observation :=
  []

def pieces (b conn : Val) : Parts Observation where
  empty := [plain b 46 4,plain b 50 2,plain b 142 6]
  flags a := [plain b 46 4,plain b 50 2,plain b 52 7,plain b 59 3,⟨b+62,5,some (a+24,8),none⟩,plain b 67 3,plain b 70 7,plain b 77 2]
  fin := [plain b 79 4,plain b 83 4,plain b 87 2]
  credit a := [⟨b+89,5,some (a+80,8),none⟩,plain b 94 7,plain b 101 2]
  queue a := [⟨b+103,5,some (a+88,8),none⟩,plain b 108 4,plain b 112 2]
  mux := [⟨b+114,4,some (conn+8,8),none⟩,plain b 118 4,plain b 122 2]
  window a := [⟨b+124,5,some (a+64,8),none⟩,plain b 129 4,plain b 133 2]
  advance a := [⟨b+135,5,some (a+112,8),none⟩,plain b 140 2]

def exitTrace (b out stack : Val) : List Observation :=
  [⟨b+148,3,none,some (out,8)⟩,plain b 151 2,⟨b+153,1,some (stack,8),none⟩]

def pathTrace (b state conn : Val) (q : Request) : List Observation :=
  startTrace b state conn ++ (if q.pings ≠ 0 then [] else
    resetTrace b conn ++ (if q.resets ≠ 0 then [] else
      setupTrace b ++ scan state q (pieces b conn) q.chain))

def publicTrace (b state conn out stack : Val) (q : Request) : List Observation :=
  pathTrace b state conn q ++ exitTrace b out stack

/-- Actual fetch and retirement up to the first normal return. -/
inductive FirstReturn (rights : Rights) (base stop : Val) : Cpu → List Observation → Cpu → Prop
  | done (s : Cpu) (returned : s.rip = stop) : FirstReturn rights base stop s [] s
  | next {s final : Cpu} {trace : List Observation} (i : Fin 38)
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
      {events : List Observation} (i : Fin 38)
      (before : t = applyWrites s first) (running : t.ms = none) (notReturned : t.rip ≠ stop)
      (fetched : fetch base t = some instructions[i.val]!)
      (grant : permits rights t i.val)
      (exec : ∀ j : Fin instructions[i.val]!.len, rights.execute (t.rip + BitVec.ofNat 64 j.val) 1)
      (rest : Scheduled rights base stop later events (step instructions[i.val]! t) final) :
      Scheduled rights base stop (first :: later) (observationAt t i.val :: events) s final

end Libp2p.ConnPending.X86_64
