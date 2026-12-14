import Models.OnDatagramX86_64
import Models.VarintPutX86_64

namespace Libp2p.OnDatagram.X86_64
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
  | 2 => rights.read (s.regs.rdi + 16) 8
  | 3 => rights.read s.regs.rsi 8
  | 17 => rights.read (s.regs.rsi + s.regs.rax) 8
  | 11 => rights.write (s.regs.rdi + 16) 8
  | 12 => rights.write s.regs.r8 8
  | 13 => rights.write (s.regs.r8 + 8) 8
  | 18 => rights.write (s.regs.r8 + s.regs.rax) 8
  | 22 | 24 => rights.read s.regs.rsp 8
  | _ => True

structure Branches (base : Val) : Prop where
  failure : canonical (base + 75#64) = true
  loop : canonical (base + 53#64) = true
  finish : canonical (base + 72#64) = true

def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 25, ∀ j : Fin instructions[i.val]!.len,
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
  query : s.regs.rsi.toNat + q.length ≤ 2^64
  state : s.regs.rdi.toNat + q.extent ≤ 2^64
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  alignedQuery : s.regs.rsi.toNat % 8 = 0
  alignedState : s.regs.rdi.toNat % 8 = 0
  alignedStack : s.regs.rsp.toNat % 16 = 8
  extentWord : s.mem.readSize .q s.regs.rdi = BitVec.ofNat 64 q.extent
  offsetWord : s.mem.readSize .q (s.regs.rdi + 8) = BitVec.ofNat 64 q.offset
  countWord : s.mem.readSize .q (s.regs.rdi + 16) = BitVec.ofNat 64 q.count
  sizeWord : s.mem.readSize .q s.regs.rsi = BitVec.ofNat 64 q.length
  payloadWord : ∀ i, i < q.words → s.mem.readSize .q (s.regs.rsi + displacement i) = q.payload i
  readExtent : rights.read s.regs.rdi 8
  readOffset : rights.read (s.regs.rdi + 8) 8
  readCount : rights.read (s.regs.rdi + 16) 8
  readSize : rights.read s.regs.rsi 8
  readBody : ∀ i, i < q.words → rights.read (s.regs.rsi + displacement i) 8
  readReturn : rights.read s.regs.rsp 8
  write : Fits q → ∀ p, Target s.regs.rdi q p → rights.write p 8
  canonicalRet : canonical (s.mem.readSize .q s.regs.rsp) = true
  externalReturn : ∀ off ∈ offsets, base + BitVec.ofNat 64 off ≠ s.mem.readSize .q s.regs.rsp
  separate : ∀ a, Region s.regs.rdi q.extent a →
    ¬Region base image.length a ∧ ¬Region s.regs.rsi q.length a ∧ ¬Region s.regs.rsp 8 a

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let reg := s.regs
  let read := match i with
    | 0 => some (reg.rdi, 8)
    | 1 => some (reg.rdi + 8, 8)
    | 2 => some (reg.rdi + 16, 8)
    | 3 => some (reg.rsi, 8)
    | 17 => some (reg.rsi + reg.rax, 8)
    | 22 | 24 => some (reg.rsp, 8)
    | _ => none
  let write := match i with
    | 11 => some (reg.rdi + 16, 8)
    | 12 => some (reg.r8, 8)
    | 13 => some (reg.r8 + 8, 8)
    | 18 => some (reg.r8 + reg.rax, 8)
    | _ => none
  ⟨s.rip, instructions[i]!.len, read, write⟩

def plain (base : Val) (off len : Nat) : Observation :=
  ⟨base + BitVec.ofNat 64 off, len, none, none⟩

def checkTrace (b s r : Val) : List Observation :=
  [⟨b,3,some (s,8),none⟩, ⟨b+3,4,some (s+8,8),none⟩, ⟨b+7,4,some (s+16,8),none⟩,
   ⟨b+11,3,some (r,8),none⟩, plain b 14 6,
   plain b 20 3, plain b 23 3, plain b 26 3, plain b 29 2]

def headerTrace (b s p : Val) : List Observation :=
  [plain b 31 3, plain b 34 3, ⟨b+37,4,none,some (s+16,8)⟩, ⟨b+41,3,none,some (p,8)⟩,
   ⟨b+44,4,none,some (p+8,8)⟩, plain b 48 5]

def loopTrace (b r p stack : Val) (i : Nat) : Nat → List Observation
  | 0 => [plain b 53 3, plain b 56 2, plain b 72 2, ⟨b+74,1,some (stack,8),none⟩]
  | n+1 => [plain b 53 3, plain b 56 2, ⟨b+58,4,some (r + displacement i,8),none⟩,
      ⟨b+62,4,none,some (p + displacement i,8)⟩,
      plain b 66 4, plain b 70 2] ++ loopTrace b r p stack (i+1) n

def publicTrace (b state query stack : Val) (q : Request) : List Observation :=
  let p := dest state q
  checkTrace b state query ++
    if Fits q then headerTrace b state p ++ loopTrace b query p stack 0 q.words
    else [plain b 75 5, ⟨b+80,1,some (stack,8),none⟩]

/-- Actual fetch and retirement up to the first normal return. -/
inductive FirstReturn (rights : Rights) (base stop : Val) : Cpu → List Observation → Cpu → Prop
  | done (s : Cpu) (returned : s.rip = stop) : FirstReturn rights base stop s [] s
  | next {s final : Cpu} {trace : List Observation} (i : Fin 25)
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
      {events : List Observation} (i : Fin 25)
      (before : t = applyWrites s first) (running : t.ms = none) (notReturned : t.rip ≠ stop)
      (fetched : fetch base t = some instructions[i.val]!)
      (grant : permits rights t i.val)
      (exec : ∀ j : Fin instructions[i.val]!.len, rights.execute (t.rip + BitVec.ofNat 64 j.val) 1)
      (rest : Scheduled rights base stop later events (step instructions[i.val]! t) final) :
      Scheduled rights base stop (first :: later) (observationAt t i.val :: events) s final

end Libp2p.OnDatagram.X86_64
