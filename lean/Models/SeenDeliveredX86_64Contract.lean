import Models.SeenDeliveredX86_64
import Models.VarintPutX86_64

namespace Libp2p.SeenDelivered.X86_64
open X86
open Libp2p.VarintPut.X86_64 (Observation Region Within)

structure Rights where
  read : Val → Nat → Prop
  write : Val → Nat → Prop
  execute : Val → Nat → Prop

def permits (rights : Rights) (s : Cpu) (site : Nat) : Prop :=
  match site with
  | 0 => rights.read (s.regs.rdi + 8) 8
  | 1 => rights.read s.regs.rdi 8
  | 4 => rights.read s.regs.rsi 2
  | 10 | 12 => rights.write s.regs.rdx 8
  | 14 => rights.read s.regs.rsp 8
  | _ => True

structure Branches (base : Val) : Prop where
  loop : canonical (base + 7#64) = true
  missing : canonical (base + 38#64) = true
  present : canonical (base + 29#64) = true
  finish : canonical (base + 45#64) = true

def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 15, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

def TableAt (rights : Rights) (mem : Mem) (table : Val) : List (BitVec 16) → Prop
  | [] => True
  | slot :: rest =>
    (mem.readSize .w table).setWidth 16 = slot ∧ rights.read table 2 ∧
      TableAt rights mem (table + 2) rest

structure Boundary (rights : Rights) (base : Val) (s : Cpu) (slots : List (BitVec 16)) : Prop where
  geometry : Geometry s.regs.rdi.toNat s.regs.rsi.toNat s.regs.rdx.toNat slots.length
  codeImage : ImageLoaded base s.mem
  entry : s.rip = base
  live : s.ms = none
  code : CodeRights rights base
  branches : Branches base
  upper : base.toNat + image.length ≤ 2^64
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  alignedStack : s.regs.rsp.toNat % 16 = 8
  headerCount : s.mem.readSize .q (s.regs.rdi + 8) = BitVec.ofNat 64 slots.length
  readCount : rights.read (s.regs.rdi + 8) 8
  readKey : rights.read s.regs.rdi 8
  readReturn : rights.read s.regs.rsp 8
  writeResult : rights.write s.regs.rdx 8
  records : TableAt rights s.mem s.regs.rsi slots
  canonicalRet : canonical (s.mem.readSize .q s.regs.rsp) = true
  externalReturn : ∀ off ∈ offsets, base + BitVec.ofNat 64 off ≠ s.mem.readSize .q s.regs.rsp
  outputSeparate : ∀ a, Region s.regs.rdx 8 a →
    ¬Region base image.length a ∧ ¬Region s.regs.rdi 16 a ∧
    ¬Region s.regs.rsi (2 * capacity) a ∧ ¬Region s.regs.rsp 8 a

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let reg := s.regs
  let read := match i with
    | 0 => some (reg.rdi + 8, 8)
    | 1 => some (reg.rdi, 8)
    | 4 => some (reg.rsi, 2)
    | 14 => some (reg.rsp, 8)
    | _ => none
  ⟨s.rip, instructions[i]!.len, read, if i = 10 ∨ i = 12 then some (reg.rdx, 8) else none⟩

def scanSites (key : Val) : List (BitVec 16) → List Nat
  | [] => [2,3,12,13,14]
  | slot :: rest =>
    if slot.zeroExtend 64 = key then [2,3,4,5,6,10,11,13,14]
    else [2,3,4,5,6,7,8,9] ++ scanSites key rest

def projected (base query output stack table : Val) (site : Nat) : Observation :=
  ⟨base + BitVec.ofNat 64 offsets[site]!, instructions[site]!.len,
    match site with
    | 0 => some (query + 8, 8)
    | 1 => some (query, 8)
    | 4 => some (table, 2)
    | 14 => some (stack, 8)
    | _ => none,
    if site = 10 ∨ site = 12 then some (output, 8) else none⟩

def projectedPath (base query output stack : Val) : Val → List Nat → List Observation
  | _, [] => []
  | table, site :: rest =>
    projected base query output stack table site ::
      projectedPath base query output stack (if site = 7 then table + 2 else table) rest

def publicTrace (base query table output stack key : Val) (slots : List (BitVec 16)) : List Observation :=
  projectedPath base query output stack table (0 :: 1 :: scanSites key slots)

/-- Actual fetch and retirement up to the first normal return. -/
inductive FirstReturn (rights : Rights) (base stop : Val) : Cpu → List Observation → Cpu → Prop
  | done (s : Cpu) (returned : s.rip = stop) : FirstReturn rights base stop s [] s
  | next {s final : Cpu} {trace : List Observation} (i : Fin 15)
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
      {events : List Observation} (i : Fin 15)
      (before : t = applyWrites s first) (running : t.ms = none) (notReturned : t.rip ≠ stop)
      (fetched : fetch base t = some instructions[i.val]!)
      (grant : permits rights t i.val)
      (exec : ∀ j : Fin instructions[i.val]!.len, rights.execute (t.rip + BitVec.ofNat 64 j.val) 1)
      (rest : Scheduled rights base stop later events (step instructions[i.val]! t) final) :
      Scheduled rights base stop (first :: later) (observationAt t i.val :: events) s final

end Libp2p.SeenDelivered.X86_64
