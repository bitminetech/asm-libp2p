import Models.IdxAddX86_64
import Models.VarintPutX86_64

namespace Libp2p.IdxAdd.X86_64
open X86
open Libp2p.VarintPut.X86_64 (Observation Region Within)

structure Rights where
  read : Val → Nat → Prop
  write : Val → Nat → Prop
  execute : Val → Nat → Prop

def slot (state : Val) (i : Nat) : Val := state + BitVec.ofNat 64 i * 4#64

def permits (rights : Rights) (s : Cpu) (site : Nat) : Prop :=
  match site with
  | 0 => rights.read (s.regs.rsi + 16) 8
  | 1 => rights.read (s.regs.rsi + 8) 8
  | 2 => rights.read s.regs.rsi 8
  | 15 => rights.read (s.regs.rdi + s.regs.rdx * 4) 4
  | 22 => rights.write (s.regs.rdi + s.regs.rdx * 4) 4
  | 24 => rights.read s.regs.rsp 8
  | _ => True

structure Branches (base : Val) : Prop where
  round : canonical (base + 18#64) = true
  loop : canonical (base + 50#64) = true
  finish : canonical (base + 68#64) = true

def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 25, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

structure Boundary (rights : Rights) (base : Val) (s : Cpu)
    (q : Request) (cells : Cells) : Prop where
  valid : Valid q cells
  codeImage : ImageLoaded base s.mem
  entry : s.rip = base
  live : s.ms = none
  code : CodeRights rights base
  branches : Branches base
  upper : base.toNat + image.length ≤ 2^64
  query : s.regs.rsi.toNat + 24 ≤ 2^64
  state : s.regs.rdi.toNat + q.slots * 4 ≤ 2^64
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  alignedQuery : s.regs.rsi.toNat % 8 = 0
  alignedState : s.regs.rdi.toNat % 4 = 0
  alignedStack : s.regs.rsp.toNat % 16 = 8
  slots : s.mem.readSize .q s.regs.rsi = BitVec.ofNat 64 q.slots
  hash : s.mem.readSize .q (s.regs.rsi + 8) = q.hash
  entryIndex : s.mem.readSize .q (s.regs.rsi + 16) = BitVec.ofNat 64 q.entry
  readSlots : rights.read s.regs.rsi 8
  readHash : rights.read (s.regs.rsi + 8) 8
  readEntry : rights.read (s.regs.rsi + 16) 8
  readReturn : rights.read s.regs.rsp 8
  readIndex : ∀ i < q.slots, rights.read (slot s.regs.rdi i) 4
  writeIndex : ∀ i < q.slots, rights.write (slot s.regs.rdi i) 4
  stateAt : ∀ i < q.slots, s.mem.readSize .d (slot s.regs.rdi i) = (cells i).setWidth 64
  canonicalRet : canonical (s.mem.readSize .q s.regs.rsp) = true
  externalReturn : ∀ off ∈ offsets, base + BitVec.ofNat 64 off ≠ s.mem.readSize .q s.regs.rsp
  separate : ∀ i < q.slots, ∀ a, Region (slot s.regs.rdi i) 4 a →
    ¬Region base image.length a ∧ ¬Region s.regs.rsi 24 a ∧ ¬Region s.regs.rsp 8 a

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let reg := s.regs
  let read := match i with
    | 0 => some (reg.rsi + 16, 8)
    | 1 => some (reg.rsi + 8, 8)
    | 2 => some (reg.rsi, 8)
    | 15 => some (reg.rdi + reg.rdx * 4, 4)
    | 24 => some (reg.rsp, 8)
    | _ => none
  ⟨s.rip, instructions[i]!.len, read, if i = 22 then some (reg.rdi + reg.rdx * 4, 4) else none⟩

def plain (base : Val) (off len : Nat) : Observation :=
  ⟨base + BitVec.ofNat 64 off, len, none, none⟩

def setupTrace (b query : Val) : List Observation :=
  [⟨b, 4, some (query+16#64,8), none⟩, ⟨b+4#64, 4, some (query+8#64,8), none⟩,
   ⟨b+8#64, 3, some (query,8), none⟩, plain b 11 2, plain b 13 5]

def roundTrace (b : Val) : List Observation :=
  [plain b 18 3, plain b 21 4, plain b 25 3, plain b 28 4, plain b 32 3,
   plain b 35 3, plain b 38 4, plain b 42 3, plain b 45 2]

def roundsTrace (b : Val) : Nat → List Observation
  | 0 => []
  | n+1 => roundTrace b ++ roundsTrace b n

def checkTrace (b state : Val) (i : Nat) : List Observation :=
  [⟨b+50#64, 4, some (slot state i,4), none⟩, plain b 54 2]

def nextTrace (b : Val) (slots i : Nat) : List Observation :=
  [plain b 56 3, plain b 59 3, plain b 62 2] ++
    if i+1 < slots then [] else [plain b 64 2, plain b 66 2]

def probeTrace (b state : Val) (slots : Nat) : List Nat → List Observation
  | [] => []
  | i :: rest => checkTrace b state i ++
      if rest = [] then [] else nextTrace b slots i ++ probeTrace b state slots rest

def exitTrace (b output stack : Val) : List Observation :=
  [⟨b+68#64, 4, none, some (output,4)⟩, plain b 72 2, ⟨b+74#64, 1, some (stack,8), none⟩]

def publicTrace (b state query stack : Val) (q : Request) (cells : Cells) : List Observation :=
  setupTrace b query ++ (roundsTrace b 64 ++ ([plain b 47 3] ++
    (probeTrace b state q.slots (visits q cells) ++ exitTrace b (slot state (target q cells)) stack)))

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

end Libp2p.IdxAdd.X86_64
