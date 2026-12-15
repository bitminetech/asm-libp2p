import Models.PeerReleaseX86_64
import Models.VarintPutX86_64

namespace Libp2p.PeerRelease.X86_64
open X86
open Libp2p.VarintPut.X86_64 (Observation Region Within)

structure Rights where
  read : Val → Nat → Prop
  write : Val → Nat → Prop
  execute : Val → Nat → Prop

def permits (rights : Rights) (s : Cpu) (site : Nat) : Prop :=
  match site with
  | 0 => rights.read s.regs.rdi 8
  | 1 => rights.write (s.regs.rdx + 4) 4
  | 5 => rights.write s.regs.rsi 8
  | 10 => rights.read s.regs.rsp 8
  | _ => True

structure Branches (base : Val) : Prop where
  loop : canonical (base + 15#64) = true
  finish : canonical (base + 37#64) = true

def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 11, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

def owned (s : Cpu) (q : Request) (a : Val) : Prop :=
  Region s.regs.rdx 184 a ∨ Region s.regs.rsi q.span a

def touched (s : Cpu) (q : Request) (a : Val) : Prop :=
  Region (s.regs.rdx + 4) 4 a ∨ Region s.regs.rsi q.span a

structure Boundary (rights : Rights) (base : Val) (s : Cpu)
    (q : Request) : Prop where
  valid : Valid q
  codeImage : ImageLoaded base s.mem
  entry : s.rip = base
  live : s.ms = none
  code : CodeRights rights base
  branches : Branches base
  upper : base.toNat + image.length ≤ 2^64
  query : s.regs.rsi.toNat + q.span ≤ 2^64
  job : s.regs.rdi.toNat + 8 ≤ 2^64
  output : s.regs.rdx.toNat + 184 ≤ 2^64
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  alignedQuery : s.regs.rsi.toNat % 8 = 0
  alignedJob : s.regs.rdi.toNat % 8 = 0
  alignedOutput : s.regs.rdx.toNat % 8 = 0
  alignedStack : s.regs.rsp.toNat % 16 = 8
  countWord : s.mem.readSize .q s.regs.rdi = BitVec.ofNat 64 q.count
  readCount : rights.read s.regs.rdi 8
  readReturn : rights.read s.regs.rsp 8
  writeState : rights.write (s.regs.rdx + 4) 4
  write : ∀ i, i < q.count → rights.write (cell s.regs.rsi i) 8
  canonicalRet : canonical (s.mem.readSize .q s.regs.rsp) = true
  externalReturn : ∀ off ∈ offsets, base + BitVec.ofNat 64 off ≠ s.mem.readSize .q s.regs.rsp
  distinct : ∀ a, Region s.regs.rdx 184 a → ¬Region s.regs.rsi q.span a
  separate : ∀ a, owned s q a →
    ¬Region base image.length a ∧ ¬Region s.regs.rdi 8 a ∧ ¬Region s.regs.rsp 8 a

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let reg := s.regs
  let read := match i with
    | 0 => some (reg.rdi, 8)
    | 10 => some (reg.rsp, 8)
    | _ => none
  let write := match i with
    | 1 => some (reg.rdx + 4, 4)
    | 5 => some (reg.rsi, 8)
    | _ => none
  ⟨s.rip, instructions[i]!.len, read, write⟩

def plain (base : Val) (off len : Nat) : Observation :=
  ⟨base + BitVec.ofNat 64 off, len, none, none⟩

def headerTrace (b job peer : Val) : List Observation :=
  [⟨b,3,some (job,8),none⟩, ⟨b+3,7,none,some (peer+4,4)⟩, plain b 10 5]

def loopTrace (b row stack : Val) (i : Nat) : Nat → List Observation
  | 0 => [plain b 15 3, plain b 18 2, plain b 37 2, ⟨b+39,1,some (stack,8),none⟩]
  | n+1 => [plain b 15 3, plain b 18 2, ⟨b+20,7,none,some (cell row i,8)⟩,
      plain b 27 4, plain b 31 4, plain b 35 2] ++ loopTrace b row stack (i+1) n

def publicTrace (b job src out stack : Val) (q : Request) : List Observation :=
  headerTrace b job out ++ loopTrace b src stack 0 q.count

/-- Actual fetch and retirement up to the first normal return. -/
inductive FirstReturn (rights : Rights) (base stop : Val) : Cpu → List Observation → Cpu → Prop
  | done (s : Cpu) (returned : s.rip = stop) : FirstReturn rights base stop s [] s
  | next {s final : Cpu} {trace : List Observation} (i : Fin 11)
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
      {events : List Observation} (i : Fin 11)
      (before : t = applyWrites s first) (running : t.ms = none) (notReturned : t.rip ≠ stop)
      (fetched : fetch base t = some instructions[i.val]!)
      (grant : permits rights t i.val)
      (exec : ∀ j : Fin instructions[i.val]!.len, rights.execute (t.rip + BitVec.ofNat 64 j.val) 1)
      (rest : Scheduled rights base stop later events (step instructions[i.val]! t) final) :
      Scheduled rights base stop (first :: later) (observationAt t i.val :: events) s final

end Libp2p.PeerRelease.X86_64
