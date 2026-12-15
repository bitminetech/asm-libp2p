import Models.PromiseAddX86_64
import Models.VarintPutX86_64

namespace Libp2p.PromiseAdd.X86_64
open X86
open Libp2p.VarintPut.X86_64 (Observation Region Within)

structure Rights where
  read : Val → Nat → Prop
  write : Val → Nat → Prop
  execute : Val → Nat → Prop

def permits (rights : Rights) (s : Cpu) (site : Nat) : Prop :=
  match site with
  | 4 => rights.read s.regs.rsi 8
  | 10 => rights.read s.regs.rdi 8
  | 11 => rights.write s.regs.rsi 8
  | 12 => rights.read (s.regs.rdi + 8) 8
  | 13 => rights.read (s.regs.rdi + 56) 8
  | 15 => rights.write (s.regs.rsi + 8) 8
  | 16 => rights.read (s.regs.rdi + 16) 8
  | 17 => rights.write (s.regs.rsi + 16) 8
  | 18 => rights.read (s.regs.rdi + 24) 8
  | 19 => rights.write (s.regs.rsi + 24) 8
  | 20 => rights.read (s.regs.rdi + 32) 8
  | 21 => rights.write (s.regs.rsi + 32) 8
  | 22 => rights.read (s.regs.rdi + 40) 8
  | 23 => rights.write (s.regs.rsi + 40) 8
  | 24 => rights.read (s.regs.rdi + 48) 8
  | 25 => rights.write (s.regs.rsi + 48) 8
  | 27 => rights.read s.regs.rsp 8
  | _ => True

structure Branches (base : Val) : Prop where
  loop : canonical (base + 12#64) = true
  found : canonical (base + 36#64) = true
  finish : canonical (base + 97#64) = true

def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 28, ∀ j : Fin instructions[i.val]!.len,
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
  job : s.regs.rdi.toNat + 64 ≤ 2^64
  output : s.regs.rsi.toNat + tableBytes ≤ 2^64
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  alignedJob : s.regs.rdi.toNat % 8 = 0
  alignedOutput : s.regs.rsi.toNat % 8 = 0
  alignedStack : s.regs.rsp.toNat % 16 = 8
  fields : Fields (s.mem.readSize .q) s.regs.rdi q
  table : Table (s.mem.readSize .q) s.regs.rsi q.peers
  readInput : ∀ d : Nat, d % 8 = 0 → d < 64 → rights.read (s.regs.rdi + BitVec.ofNat 64 d) 8
  readRow : ∀ p, InTable s.regs.rsi p → rights.read p 8
  readReturn : rights.read s.regs.rsp 8
  write : ∀ p, InTable s.regs.rsi p → ∀ d : Nat, d % 8 = 0 → d ≤ 48 →
    rights.write (p + BitVec.ofNat 64 d) 8
  canonicalRet : canonical (s.mem.readSize .q s.regs.rsp) = true
  externalReturn : ∀ off ∈ offsets, base + BitVec.ofNat 64 off ≠ s.mem.readSize .q s.regs.rsp
  separate : ∀ a, owned s q a →
    ¬Region base image.length a ∧ ¬Region s.regs.rdi 64 a ∧ ¬Region s.regs.rsp 8 a

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let reg := s.regs
  let read := match i with
    | 4 => some (reg.rsi, 8)
    | 10 => some (reg.rdi, 8)
    | 12 => some ((reg.rdi + 8), 8)
    | 13 => some ((reg.rdi + 56), 8)
    | 16 => some ((reg.rdi + 16), 8)
    | 18 => some ((reg.rdi + 24), 8)
    | 20 => some ((reg.rdi + 32), 8)
    | 22 => some ((reg.rdi + 40), 8)
    | 24 => some ((reg.rdi + 48), 8)
    | 27 => some (reg.rsp, 8)
    | _ => none
  let write := match i with
    | 11 => some (reg.rsi, 8)
    | 15 => some ((reg.rsi + 8), 8)
    | 17 => some ((reg.rsi + 16), 8)
    | 19 => some ((reg.rsi + 24), 8)
    | 21 => some ((reg.rsi + 32), 8)
    | 23 => some ((reg.rsi + 40), 8)
    | 25 => some ((reg.rsi + 48), 8)
    | _ => none
  ⟨s.rip, instructions[i]!.len, read, write⟩

def plain (base : Val) (off len : Nat) : Observation :=
  ⟨base + BitVec.ofNat 64 off, len, none, none⟩

def foundTrace (b request p stack : Val) : List Observation :=
  [⟨(b + 36),3,some (request,8),none⟩, ⟨(b + 39),3,none,some (p,8)⟩, ⟨(b + 42),4,some ((request + 8),8),none⟩,
    ⟨(b + 46),4,some ((request + 56),8),none⟩, plain b 50 3, ⟨(b + 53),4,none,some ((p + 8),8)⟩,
    ⟨(b + 57),4,some ((request + 16),8),none⟩, ⟨(b + 61),4,none,some ((p + 16),8)⟩, ⟨(b + 65),4,some ((request + 24),8),none⟩,
    ⟨(b + 69),4,none,some ((p + 24),8)⟩, ⟨(b + 73),4,some ((request + 32),8),none⟩, ⟨(b + 77),4,none,some ((p + 32),8)⟩,
    ⟨(b + 81),4,some ((request + 40),8),none⟩, ⟨(b + 85),4,none,some ((p + 40),8)⟩, ⟨(b + 89),4,some ((request + 48),8),none⟩,
    ⟨(b + 93),4,none,some ((p + 48),8)⟩, plain b 97 2, ⟨(b + 99),1,some (stack,8),none⟩]

def loopTrace (b request row stack : Val) (vacant : List Bool) : List Observation :=
  scan [plain b 12 4, plain b 16 2, plain b 97 2,
    ⟨(b + 99),1,some (stack,8),none⟩]
    (fun p => [plain b 12 4, plain b 16 2, ⟨(b + 18),3,some (p,8),none⟩,
    plain b 21 3, plain b 24 2])
    [plain b 26 4, plain b 30 4, plain b 34 2]
    (fun p => foundTrace b request p stack) row vacant

def publicTrace (b request row stack : Val) (q : Request) : List Observation :=
  [plain b 0 5, plain b 5 7] ++ loopTrace b request row stack (slots q)

/-- Actual fetch and retirement up to the first normal return. -/
inductive FirstReturn (rights : Rights) (base stop : Val) : Cpu → List Observation → Cpu → Prop
  | done (s : Cpu) (returned : s.rip = stop) : FirstReturn rights base stop s [] s
  | next {s final : Cpu} {trace : List Observation} (i : Fin 28)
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
      {events : List Observation} (i : Fin 28)
      (before : t = applyWrites s first) (running : t.ms = none) (notReturned : t.rip ≠ stop)
      (fetched : fetch base t = some instructions[i.val]!)
      (grant : permits rights t i.val)
      (exec : ∀ j : Fin instructions[i.val]!.len, rights.execute (t.rip + BitVec.ofNat 64 j.val) 1)
      (rest : Scheduled rights base stop later events (step instructions[i.val]! t) final) :
      Scheduled rights base stop (first :: later) (observationAt t i.val :: events) s final

end Libp2p.PromiseAdd.X86_64
