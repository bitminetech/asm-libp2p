import Models.PeerIdX86_64
import Models.VarintPutX86_64

namespace Libp2p.PeerId.X86_64
open X86
open Libp2p.VarintPut.X86_64 (Observation Region Within)

structure Rights where
  read : Val → Nat → Prop
  write : Val → Nat → Prop
  execute : Val → Nat → Prop

def permits (rights : Rights) (s : Cpu) (site : Nat) : Prop :=
  match site with
  | 0 => rights.read s.regs.rdi 8
  | 1 => rights.read (s.regs.rdi + 8) 8
  | 17 => rights.read (s.regs.rsi + s.regs.rax) 1
  | 3 => rights.write (s.regs.rdx + 8) 1
  | 5 => rights.write (s.regs.rdx + 9) 1
  | 6 => rights.write (s.regs.rdx + 10) 1
  | 8 => rights.write (s.regs.rdx + 11) 1
  | 9 => rights.write (s.regs.rdx + 12) 1
  | 10 => rights.write (s.regs.rdx + 13) 1
  | 12 => rights.write s.regs.rdx 8
  | 18 => rights.write (s.regs.r9 + s.regs.rax) 1
  | 22 => rights.read s.regs.rsp 8
  | _ => True

structure Branches (base : Val) : Prop where
  loop : canonical (base + 57#64) = true
  finish : canonical (base + 77#64) = true

def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 23, ∀ j : Fin instructions[i.val]!.len,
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
  query : s.regs.rsi.toNat + q.span ≤ 2^64
  job : s.regs.rdi.toNat + 16 ≤ 2^64
  output : s.regs.rdx.toNat + 56 ≤ 2^64
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  alignedQuery : s.regs.rsi.toNat % 8 = 0
  alignedJob : s.regs.rdi.toNat % 8 = 0
  alignedOutput : s.regs.rdx.toNat % 8 = 0
  alignedStack : s.regs.rsp.toNat % 16 = 8
  countWord : s.mem.readSize .q s.regs.rdi = BitVec.ofNat 64 q.count
  offsetWord : s.mem.readSize .q (s.regs.rdi + 8) = BitVec.ofNat 64 q.offset
  data : ∀ i, i < q.count → s.mem.read (source s.regs.rsi q + displacement i) = q.payload i
  readCount : rights.read s.regs.rdi 8
  readOffset : rights.read (s.regs.rdi + 8) 8
  readBody : ∀ i, i < q.count → rights.read (source s.regs.rsi q + displacement i) 1
  readReturn : rights.read s.regs.rsp 8
  writeCount : rights.write s.regs.rdx 8
  write : ∀ p, Region s.regs.rdx 56 p → rights.write p 1
  canonicalRet : canonical (s.mem.readSize .q s.regs.rsp) = true
  externalReturn : ∀ off ∈ offsets, base + BitVec.ofNat 64 off ≠ s.mem.readSize .q s.regs.rsp
  separate : ∀ a, Region s.regs.rdx 56 a →
    ¬Region base image.length a ∧ ¬Region s.regs.rsi q.span a ∧
      ¬Region s.regs.rdi 16 a ∧ ¬Region s.regs.rsp 8 a

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let reg := s.regs
  let read := match i with
    | 0 => some (reg.rdi, 8)
    | 1 => some (reg.rdi + 8, 8)
    | 17 => some (reg.rsi + reg.rax, 1)
    | 22 => some (reg.rsp, 8)
    | _ => none
  let write := match i with
    | 3 => some (reg.rdx + 8, 1)
    | 5 => some (reg.rdx + 9, 1)
    | 6 => some (reg.rdx + 10, 1)
    | 8 => some (reg.rdx + 11, 1)
    | 9 => some (reg.rdx + 12, 1)
    | 10 => some (reg.rdx + 13, 1)
    | 12 => some (reg.rdx, 8)
    | 18 => some (reg.r9 + reg.rax, 1)
    | _ => none
  ⟨s.rip, instructions[i]!.len, read, write⟩

def plain (base : Val) (off len : Nat) : Observation :=
  ⟨base + BitVec.ofNat 64 off, len, none, none⟩

def headerTrace (b s p : Val) (_q : Request) : List Observation :=
  [⟨b,3,some (s,8),none⟩, ⟨b+3,4,some (s+8,8),none⟩, plain b 7 3,
   ⟨b+10,4,none,some (p+8,1)⟩, plain b 14 4, ⟨b+18,4,none,some (p+9,1)⟩,
   ⟨b+22,4,none,some (p+10,1)⟩, plain b 26 4, ⟨b+30,4,none,some (p+11,1)⟩,
   ⟨b+34,4,none,some (p+12,1)⟩, ⟨b+38,3,none,some (p+13,1)⟩, plain b 41 4,
   ⟨b+45,3,none,some (p,8)⟩, plain b 48 4, plain b 52 5]

def loopTrace (b r p stack : Val) (i : Nat) : Nat → List Observation
  | 0 => [plain b 57 3, plain b 60 2, plain b 77 2, ⟨b+79,1,some (stack,8),none⟩]
  | n+1 => [plain b 57 3, plain b 60 2, ⟨b+62,5,some (r + displacement i,1),none⟩,
      ⟨b+67,4,none,some (p + displacement i,1)⟩,
      plain b 71 4, plain b 75 2] ++ loopTrace b r p stack (i+1) n

def publicTrace (b job src out stack : Val) (q : Request) : List Observation :=
  headerTrace b job out q ++ loopTrace b (source src q) (dest out q) stack 0 q.count

/-- Actual fetch and retirement up to the first normal return. -/
inductive FirstReturn (rights : Rights) (base stop : Val) : Cpu → List Observation → Cpu → Prop
  | done (s : Cpu) (returned : s.rip = stop) : FirstReturn rights base stop s [] s
  | next {s final : Cpu} {trace : List Observation} (i : Fin 23)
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
      {events : List Observation} (i : Fin 23)
      (before : t = applyWrites s first) (running : t.ms = none) (notReturned : t.rip ≠ stop)
      (fetched : fetch base t = some instructions[i.val]!)
      (grant : permits rights t i.val)
      (exec : ∀ j : Fin instructions[i.val]!.len, rights.execute (t.rip + BitVec.ofNat 64 j.val) 1)
      (rest : Scheduled rights base stop later events (step instructions[i.val]! t) final) :
      Scheduled rights base stop (first :: later) (observationAt t i.val :: events) s final

end Libp2p.PeerId.X86_64
