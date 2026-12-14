import Models.OnStreamCloseX86_64
import Models.VarintPutX86_64

namespace Libp2p.OnStreamClose.X86_64
open X86
open Libp2p.VarintPut.X86_64 (Observation Region Within)

structure Rights where
  read : Val → Nat → Prop
  write : Val → Nat → Prop
  execute : Val → Nat → Prop

def permits (rights : Rights) (s : Cpu) (site : Nat) : Prop :=
  match site with
  | 0 => rights.read (s.regs.rsi+16) 8
  | 2 => rights.read (s.regs.rdi+1320) 8
  | 5 => rights.read (s.regs.rdi+1312) 8
  | 6 => rights.read (s.regs.rdi + s.regs.r9) 8
  | 12 => rights.read (s.regs.rdi + s.regs.r9+32) 8
  | 14 => rights.read (s.regs.rdi + s.regs.r9+24) 8
  | 18 => rights.write (s.regs.rdi + s.regs.r9+24) 8
  | 20 => rights.read (s.regs.rsp) 8
  | _ => True

structure Branches (base : Val) : Prop where
  finish : canonical (base + 80#64) = true

def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 21, ∀ j : Fin instructions[i.val]!.len,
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
  query : s.regs.rsi.toNat + 24 ≤ 2^64
  job : s.regs.rdi.toNat + q.extent ≤ 2^64
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  alignedQuery : s.regs.rsi.toNat % 8 = 0
  alignedJob : s.regs.rdi.toNat % 8 = 0
  alignedStack : s.regs.rsp.toNat % 16 = 8
  data : DataAt (s.mem.readSize .q) s.regs.rdi s.regs.rsi q
  table : rights.read (s.regs.rdi + 1312) 8
  count : rights.read (s.regs.rdi + 1320#64) 8
  handle : rights.read (s.regs.rsi + 16#64) 8
  row : inTable q → let p := record s.regs.rdi q
    rights.read p 8 ∧ rights.read (p+32#64) 8 ∧ rights.read (p+24#64) 8 ∧ rights.write (p+24#64) 8
  readReturn : rights.read s.regs.rsp 8
  canonicalRet : canonical (s.mem.readSize .q s.regs.rsp) = true
  externalReturn : ∀ off ∈ offsets, base + BitVec.ofNat 64 off ≠ s.mem.readSize .q s.regs.rsp
  separate : ∀ a, Region s.regs.rdi q.extent a →
    ¬Region base image.length a ∧ ¬Region s.regs.rsi 24 a ∧
      ¬Region s.regs.rsp 8 a

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let reg := s.regs
  let read := match i with
    | 0 => some (reg.rsi+16,8)
    | 2 => some (reg.rdi+1320,8)
    | 5 => some (reg.rdi+1312,8)
    | 6 => some (reg.rdi + reg.r9,8)
    | 12 => some (reg.rdi + reg.r9+32,8)
    | 14 => some (reg.rdi + reg.r9+24,8)
    | 20 => some (reg.rsp,8)
    | _ => none
  let write := match i with
    | 18 => some (reg.rdi + reg.r9+24,8)
    | _ => none
  ⟨s.rip, instructions[i]!.len, read, write⟩

def plain (base : Val) (off len : Nat) : Observation :=
  ⟨base + BitVec.ofNat 64 off, len, none, none⟩

def publicTrace (b state input stack : Val) (q : Request) : List Observation :=
  let ptr := record state q
  route q
    [⟨b,4,some (input+16,8),none⟩,plain b 4 3,⟨b+7,7,some (state+1320,8),none⟩,plain b 14 2]
    [plain b 16 7,⟨b+23,7,some (state+1312,8),none⟩,⟨b+30,4,some (ptr,8),none⟩,plain b 34 4,plain b 38 3,plain b 41 2]
    [plain b 43 4,plain b 47 2]
    [⟨b+49,6,some (ptr+32,8),none⟩,plain b 55 2]
    [⟨b+57,5,some (ptr+24,8),none⟩,plain b 62 7,plain b 69 2]
    [plain b 71 4,⟨b+75,5,none,some (ptr+24,8)⟩]
    [plain b 80 2,⟨b+82,1,some (stack,8),none⟩]

/-- Actual fetch and retirement up to the first normal return. -/
inductive FirstReturn (rights : Rights) (base stop : Val) : Cpu → List Observation → Cpu → Prop
  | done (s : Cpu) (returned : s.rip = stop) : FirstReturn rights base stop s [] s
  | next {s final : Cpu} {trace : List Observation} (i : Fin 21)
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
      {events : List Observation} (i : Fin 21)
      (before : t = applyWrites s first) (running : t.ms = none) (notReturned : t.rip ≠ stop)
      (fetched : fetch base t = some instructions[i.val]!)
      (grant : permits rights t i.val)
      (exec : ∀ j : Fin instructions[i.val]!.len, rights.execute (t.rip + BitVec.ofNat 64 j.val) 1)
      (rest : Scheduled rights base stop later events (step instructions[i.val]! t) final) :
      Scheduled rights base stop (first :: later) (observationAt t i.val :: events) s final

end Libp2p.OnStreamClose.X86_64
