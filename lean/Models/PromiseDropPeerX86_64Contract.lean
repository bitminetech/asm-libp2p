import Models.PromiseDropPeerX86_64
import Models.VarintPutX86_64

namespace Libp2p.PromiseDropPeer.X86_64
open X86
open Libp2p.VarintPut.X86_64 (Observation Region Within)

structure Rights where
  read : Val → Nat → Prop
  write : Val → Nat → Prop
  execute : Val → Nat → Prop

def permits (rights : Rights) (s : Cpu) (site : Nat) : Prop :=
  match site with
  | 0 => rights.read s.regs.rsi 8
  | 1 => rights.read (s.regs.rdi + 1440) 8
  | 6 => rights.read s.regs.rax 8
  | 8 => rights.write s.regs.rax 8
  | 13 => rights.read s.regs.rsp 8
  | _ => True

structure Branches (base : Val) : Prop where
  loop : canonical (base + 18#64) = true
  advance : canonical (base + 35#64) = true
  finish : canonical (base + 44#64) = true

def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 14, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

def table (s : Cpu) (o : Nat) := s.regs.rdi + BitVec.ofNat 64 o
def peer (s : Cpu) := s.mem.readSize .q s.regs.rsi
def caller (s : Cpu) := s.mem.readSize .q s.regs.rsp

structure Boundary (rights : Rights) (base : Val) (s : Cpu) (extent offset : Nat) : Prop where
  geometry : Geometry s.regs.rdi s.regs.rsi extent offset
  codeImage : ImageLoaded base s.mem
  entry : s.rip = base
  live : s.ms = none
  code : CodeRights rights base
  branches : Branches base
  upper : base.toNat + image.length ≤ 2^64
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  alignedStack : s.regs.rsp.toNat % 16 = 8
  headerOffset : s.mem.readSize .q (s.regs.rdi + 1440) = BitVec.ofNat 64 offset
  readOffset : rights.read (s.regs.rdi + 1440) 8
  readKey : rights.read s.regs.rsi 8
  readReturn : rights.read s.regs.rsp 8
  records : ∀ j < capacity, let a := record (table s offset) j
    rights.read a 8 ∧ rights.write a 8
  canonicalRet : canonical (caller s) = true
  externalReturn : ∀ off ∈ offsets, base + BitVec.ofNat 64 off ≠ caller s
  separate : ∀ a, Region s.regs.rdi extent a →
    ¬Region base image.length a ∧ ¬Region s.regs.rsi 8 a ∧ ¬Region s.regs.rsp 8 a
  canonicalState : ∀ a, Region s.regs.rdi extent a → canonical a = true
  canonicalQuery : ∀ a, Region s.regs.rsi 8 a → canonical a = true
  canonicalStack : ∀ a, Region s.regs.rsp 8 a → canonical a = true
  canonicalText : ∀ a, Region base image.length a → canonical a = true

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 0 => some (s.regs.rsi, 8)
    | 1 => some (s.regs.rdi + 1440, 8)
    | 6 => some (s.regs.rax, 8)
    | 13 => some (s.regs.rsp, 8)
    | _ => none
  ⟨s.rip, instructions[i]!.len, read, if i = 8 then some (s.regs.rax, 8) else none⟩

def setupTrace (base state query : Val) : List Observation :=
  [⟨base, 3, some (query,8), none⟩, ⟨base+3, 7, some (state+1440,8), none⟩,
   ⟨base+10, 3, none, none⟩, ⟨base+13, 5, none, none⟩]

def rowTrace (base p : Val) (hit : Bool) : List Observation :=
  [⟨base+18,3,none,none⟩, ⟨base+21,2,none,none⟩,
   ⟨base+23,3,some (p,8),none⟩, ⟨base+26,2,none,none⟩] ++
  (if hit then [⟨base+28,7,none,some (p,8)⟩] else []) ++
  [⟨base+35,4,none,none⟩, ⟨base+39,3,none,none⟩, ⟨base+42,2,none,none⟩]

def scanTrace (m : Mem) (base stack key cursor : Val) : Nat → List Observation
  | 0 => [⟨base+18,3,none,none⟩, ⟨base+21,2,none,none⟩,
          ⟨base+44,2,none,none⟩, ⟨base+46,1,some (stack,8),none⟩]
  | n+1 => rowTrace base cursor (m.readSize .q cursor == key) ++
      scanTrace m base stack key (cursor + 56) n

def events (base : Val) (s : Cpu) (offset : Nat) :=
  setupTrace base s.regs.rdi s.regs.rsi ++
  scanTrace s.mem base s.regs.rsp (peer s) (table s offset) capacity

def sweep (source : Mem) (key cursor : Val) : Nat → Mem → Mem
  | 0, m => m
  | n+1, m => sweep source key (cursor + 56) n
      (if source.readSize .q cursor = key then m.writeSize .q cursor vacant else m)

/-- Actual fetch and retirement up to the first normal return. -/
inductive FirstReturn (rights : Rights) (base stop : Val) : Cpu → List Observation → Cpu → Prop
  | done (s : Cpu) (returned : s.rip = stop) : FirstReturn rights base stop s [] s
  | next {s final : Cpu} {trace : List Observation} (i : Fin 14)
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
  t.regs.rdi = s.regs.rdi ∧ t.regs.rdx = s.regs.rdx ∧ t.regs.r8 = s.regs.r8 ∧ t.regs.r9 = s.regs.r9 ∧
  t.regs.r10 = s.regs.r10 ∧ t.regs.r11 = s.regs.r11 ∧
  t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧ t.xmm = s.xmm ∧ t.mxcsr = s.mxcsr ∧ t.mmx = s.mmx

def applyWrites (s : Cpu) (writes : List Peer) : Cpu :=
  writes.foldl (fun cpu w => {cpu with mem := cpu.mem.write w.1 w.2}) s

inductive Scheduled (rights : Rights) (base stop : Val) :
    List (List Peer) → List Observation → Cpu → Cpu → Prop where
  | done (s : Cpu) (last : List Peer) (returned : s.rip = stop) :
    Scheduled rights base stop [last] [] s (applyWrites s last)
  | next {s t final : Cpu} {first : List Peer} {later : List (List Peer)}
      {events : List Observation} (i : Fin 14)
      (before : t = applyWrites s first) (running : t.ms = none) (notReturned : t.rip ≠ stop)
      (fetched : fetch base t = some instructions[i.val]!)
      (grant : permits rights t i.val)
      (exec : ∀ j : Fin instructions[i.val]!.len, rights.execute (t.rip + BitVec.ofNat 64 j.val) 1)
      (rest : Scheduled rights base stop later events (step instructions[i.val]! t) final) :
      Scheduled rights base stop (first :: later) (observationAt t i.val :: events) s final

end Libp2p.PromiseDropPeer.X86_64
