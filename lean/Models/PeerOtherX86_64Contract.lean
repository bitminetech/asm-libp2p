import Models.PeerOtherX86_64
import Models.VarintPutX86_64

namespace Libp2p.PeerOther.X86_64
open X86
open Libp2p.VarintPut.X86_64 (Observation Region Within)

structure Rights where
  read : Val → Nat → Prop
  write : Val → Nat → Prop
  execute : Val → Nat → Prop

def permits (rights : Rights) (s : Cpu) (site : Nat) : Prop :=
  match site with
  | 0 => rights.read (s.regs.rdi + 1296) 8
  | 1 => rights.read (s.regs.rdi + 1304) 8
  | 2 => rights.read s.regs.rsi 8
  | 3 => rights.read (s.regs.rsi + 8) 8
  | 8 => rights.read (s.regs.rdi + s.regs.rax + 4) 4
  | 10 => rights.read (s.regs.rdi + s.regs.rax + 16) 8
  | 17 => rights.write s.regs.rdx 8
  | 19 => rights.read s.regs.rsp 8
  | _ => True

structure Branches (base : Val) : Prop where
  loop : canonical (base + 21#64) = true
  advance : canonical (base + 47#64) = true
  absent : canonical (base + 58#64) = true
  finish : canonical (base + 60#64) = true

def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 20, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

def TableAt (rights : Rights) (memory : Mem) (state : Val) (cursor : Nat) : List Entry → Prop
  | [] => True
  | entry :: rest =>
    let p := state + BitVec.ofNat 64 cursor
    ⟨(memory.readSize .d (p + 4#64)).setWidth 32, memory.readSize .q (p + 16#64)⟩ = entry ∧
    rights.read (p + 4#64) 4 ∧ rights.read (p + 16#64) 8 ∧
    TableAt rights memory state (cursor + stride) rest

/-- The accessible extents and actual caller return slot are provided separately from table metadata. -/
structure Boundary (rights : Rights) (base : Val) (s : Cpu)
    (extent table excluded : Nat) (rows : List Entry) : Prop where
  geometry : Geometry s.regs.rdi.toNat extent table rows.length
  codeImage : ImageLoaded base s.mem
  entry : s.rip = base
  live : s.ms = none
  code : CodeRights rights base
  branches : Branches base
  upper : base.toNat + image.length ≤ 2^64
  query : s.regs.rsi.toNat + 16 ≤ 2^64
  result : s.regs.rdx.toNat + 8 ≤ 2^64
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  alignedQuery : s.regs.rsi.toNat % 8 = 0
  alignedResult : s.regs.rdx.toNat % 8 = 0
  alignedStack : s.regs.rsp.toNat % 16 = 8
  headerOffset : s.mem.readSize .q (s.regs.rdi + 1296) = BitVec.ofNat 64 table
  headerCount : s.mem.readSize .q (s.regs.rdi + 1304) = BitVec.ofNat 64 rows.length
  readOffset : rights.read (s.regs.rdi + 1296) 8
  readCount : rights.read (s.regs.rdi + 1304) 8
  readKey : rights.read s.regs.rsi 8
  readExclusion : rights.read (s.regs.rsi + 8) 8
  readReturn : rights.read s.regs.rsp 8
  writeResult : rights.write s.regs.rdx 8
  excludedRead : s.mem.readSize .q (s.regs.rsi + 8) = BitVec.ofNat 64 excluded
  excludedSlot : ∃ i : Fin rows.length, excluded = table + i.val * stride
  records : TableAt rights s.mem s.regs.rdi table rows
  canonicalRet : canonical (s.mem.readSize .q s.regs.rsp) = true
  externalReturn : ∀ off ∈ offsets, base + BitVec.ofNat 64 off ≠ s.mem.readSize .q s.regs.rsp
  outputSeparate : ∀ a, Region s.regs.rdx 8 a →
    ¬Region base image.length a ∧ ¬Region s.regs.rdi extent a ∧
    ¬Region s.regs.rsi 16 a ∧ ¬Region s.regs.rsp 8 a

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let reg := s.regs
  let read := match i with
    | 0 => some (reg.rdi + 1296, 8)
    | 1 => some (reg.rdi + 1304, 8)
    | 2 => some (reg.rsi, 8)
    | 3 => some (reg.rsi + 8, 8)
    | 8 => some (reg.rdi + reg.rax + 4, 4)
    | 10 => some (reg.rdi + reg.rax + 16, 8)
    | 19 => some (reg.rsp, 8)
    | _ => none
  ⟨s.rip, instructions[i]!.len, read, if i = 17 then some (reg.rdx, 8) else none⟩

def middleEvent (base state cursor : Val) (i : Nat) : Observation :=
  ⟨base + BitVec.ofNat 64 offsets[i]!, instructions[i]!.len,
    if i = 8 then some (state + cursor + 4#64, 4)
    else if i = 10 then some (state + cursor + 16#64, 8) else none, none⟩

/-- The instruction path and data widths depend on the public search gates. -/
def scanTrace (base state peer : Val) (excluded cursor : Nat) : List Entry → List Observation
  | [] => [4,5,16].map (middleEvent base state (BitVec.ofNat 64 cursor))
  | entry :: rows =>
    let event :=  middleEvent base state (BitVec.ofNat 64 cursor)
    let retry := fun head => (head ++ [13,14,15]).map event ++
      scanTrace base state peer excluded (cursor + stride) rows
    if cursor = excluded then retry [4,5,6,7]
    else if entry.phase ≠ 6#32 then retry [4,5,6,7,8,9]
    else if entry.peer ≠ peer then retry [4,5,6,7,8,9,10,11]
    else [4,5,6,7,8,9,10,11,12].map event

def setupTrace (base state query : Val) : List Observation :=
  [⟨base, 7, some (state+1296#64,8), none⟩, ⟨base+7#64, 7, some (state+1304#64,8), none⟩,
   ⟨base+14#64, 3, some (query,8), none⟩, ⟨base+17#64, 4, some (query+8#64,8), none⟩]

def exitTrace (base result stack : Val) : List Observation :=
  [⟨base+60#64, 3, none, some (result,8)⟩, ⟨base+63#64, 2, none, none⟩,
   ⟨base+65#64, 1, some (stack,8), none⟩]

def publicTrace (base state query result stack key : Val) (excluded table : Nat)
    (rows : List Entry) : List Observation :=
  setupTrace base state query ++ (scanTrace base state key excluded table rows ++ exitTrace base result stack)

/-- Actual fetch and retirement up to the first normal return. -/
inductive FirstReturn (rights : Rights) (base stop : Val) : Cpu → List Observation → Cpu → Prop
  | done (s : Cpu) (returned : s.rip = stop) : FirstReturn rights base stop s [] s
  | next {s final : Cpu} {trace : List Observation} (i : Fin 20)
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
  t.regs.rdi = s.regs.rdi ∧ t.regs.rsi = s.regs.rsi ∧
  t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧ t.xmm = s.xmm ∧ t.mxcsr = s.mxcsr ∧ t.mmx = s.mmx

def applyWrites (s : Cpu) (writes : List Peer) : Cpu :=
  writes.foldl (fun cpu w => {cpu with mem := cpu.mem.write w.1 w.2}) s

inductive Scheduled (rights : Rights) (base stop : Val) :
    List (List Peer) → List Observation → Cpu → Cpu → Prop where
  | done (s : Cpu) (last : List Peer) (returned : s.rip = stop) :
    Scheduled rights base stop [last] [] s (applyWrites s last)
  | next {s t final : Cpu} {first : List Peer} {later : List (List Peer)}
      {events : List Observation} (i : Fin 20)
      (before : t = applyWrites s first) (running : t.ms = none) (notReturned : t.rip ≠ stop)
      (fetched : fetch base t = some instructions[i.val]!)
      (grant : permits rights t i.val)
      (exec : ∀ j : Fin instructions[i.val]!.len, rights.execute (t.rip + BitVec.ofNat 64 j.val) 1)
      (rest : Scheduled rights base stop later events (step instructions[i.val]! t) final) :
      Scheduled rights base stop (first :: later) (observationAt t i.val :: events) s final

end Libp2p.PeerOther.X86_64
