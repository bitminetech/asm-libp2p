import Models.PartialFlagsX86_64
import Models.VarintPutX86_64

namespace Libp2p.PartialFlags.X86_64
open X86
open Libp2p.VarintPut.X86_64 (Observation Region Within)

structure Rights where
  read : Val → Nat → Prop
  write : Val → Nat → Prop
  execute : Val → Nat → Prop

def input (s : Cpu) : Input :=
  ⟨s.regs.rdi, s.regs.rsi, s.regs.rdx, s.mem.readSize .q⟩

def dataRead (s : Cpu) : Nat → Option (Val × Nat)
  | 1 => some (s.regs.rdi + 1216#64, 8)
  | 3 => some (s.regs.rsi, 8)
  | 5 => some (s.regs.rdi + 1328#64, 8)
  | 6 => some (s.regs.rdi + s.regs.rcx + 72#64, 8)
  | 8 => some (s.regs.rdi + 1352#64, 8)
  | 9 => some (s.regs.rsi + 8#64, 8)
  | 11 => some (s.regs.rdi + 1360#64, 8)
  | 12 => some (s.regs.rdi + s.regs.rax, 8)
  | 19 => some (s.regs.rsp, 8)
  | _ => none

def permits (rights : Rights) (s : Cpu) (site : Nat) : Prop :=
  (match dataRead s site with
    | some (address, width) => rights.read address width
    | none => True) ∧
  (site = 17 → rights.write s.regs.rdx 8)

structure Branches (base : Val) : Prop where
  missing : canonical (base + 76#64) = true
  finish : canonical (base + 78#64) = true

def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 20, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

structure Boundary (rights : Rights) (base : Val) (s : Cpu) (bytes : Nat) : Prop where
  geometry : (input s).Geometry bytes
  codeImage : ImageLoaded base s.mem
  entry : s.rip = base
  live : s.ms = none
  code : CodeRights rights base
  branches : Branches base
  upper : base.toNat + image.length ≤ 2^64
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  alignedStack : s.regs.rsp.toNat % 16 = 8
  readConfig : rights.read (offset (input s).state stateConfigOffset) 8
  readPeer : (input s).enabled ≠ 0#64 → rights.read (input s).query 8
  readPeerTable : (input s).enabled ≠ 0#64 →
    rights.read (offset (input s).state statePeerTableOffset) 8
  readCapability : (input s).enabled ≠ 0#64 → rights.read (input s).capabilityAddress 8
  readTopicCount : (input s).enabled ≠ 0#64 → negotiated (input s).capability = true →
    rights.read (offset (input s).state stateTopicCountOffset) 8
  readTopic : (input s).enabled ≠ 0#64 → negotiated (input s).capability = true →
    rights.read (offset (input s).query topicQueryOffset) 8
  readSubscriptionTable : (input s).enabled ≠ 0#64 → negotiated (input s).capability = true →
    rights.read (offset (input s).state stateSubscriptionTableOffset) 8
  readSubscription : (input s).enabled ≠ 0#64 → negotiated (input s).capability = true →
    rights.read (input s).subscriptionAddress 8
  readReturn : rights.read s.regs.rsp 8
  writeResult : rights.write (input s).output 8
  canonicalRet : canonical (s.mem.readSize .q s.regs.rsp) = true
  externalReturn : ∀ off ∈ offsets, base + BitVec.ofNat 64 off ≠ s.mem.readSize .q s.regs.rsp
  outputSeparate : ∀ a, Region s.regs.rdx 8 a →
    ¬Region base image.length a ∧ ¬Region s.regs.rdi bytes a ∧
    ¬Region s.regs.rsi 16 a ∧ ¬Region s.regs.rsp 8 a

def observationAt (s : Cpu) (i : Nat) : Observation :=
  ⟨s.rip, instructions[i]!.len, dataRead s i,
    if i = 17 then some (s.regs.rdx, 8) else none⟩

def path (i : Input) : List Nat :=
  if i.enabled = 0#64 then [0, 1, 2, 17, 18, 19]
  else if negotiated i.capability then [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19]
  else [0, 1, 2, 3, 4, 5, 6, 7, 16, 17, 18, 19]

def projected (base stack : Val) (i : Input) (site : Nat) : Observation :=
  ⟨base + BitVec.ofNat 64 offsets[site]!, instructions[site]!.len,
    match site with
    | 1 => some (offset i.state stateConfigOffset, 8)
    | 3 => some (i.query, 8)
    | 5 => some (offset i.state statePeerTableOffset, 8)
    | 6 => some (i.capabilityAddress, 8)
    | 8 => some (offset i.state stateTopicCountOffset, 8)
    | 9 => some (offset i.query topicQueryOffset, 8)
    | 11 => some (offset i.state stateSubscriptionTableOffset, 8)
    | 12 => some (i.subscriptionAddress, 8)
    | 19 => some (stack, 8)
    | _ => none,
    if site = 17 then some (i.output, 8) else none⟩

def trace (base stack : Val) (i : Input) : List Observation := (path i).map (projected base stack i)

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

end Libp2p.PartialFlags.X86_64
