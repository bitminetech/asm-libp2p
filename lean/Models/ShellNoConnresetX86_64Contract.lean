import Models.ShellNoConnresetX86_64
import Models.PeerReleaseX86_64Contract

namespace Libp2p.ShellNoConnreset.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)

def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
def frame (s : Cpu) := s.regs.rsp - 88
def link (s : Cpu) := frame s - 8
def arg (s : Cpu) := frame s + 72
def field (s : Cpu) := s.regs.rdi

def Kept (s t : Cpu) : Prop :=
  t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧
  t.regs.r13 = s.regs.r13 ∧ t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15 ∧
  t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧
  t.mxcsr &&& 0xffffffc0#32 = s.mxcsr &&& 0xffffffc0#32

def privateBytes (s : Cpu) (a : Val) :=
  Region (link s) 8 a ∨ Region (frame s) 32 a ∨ (∃ i, i ∈ [32,40,48,56,64,72] ∧ Region (frame s+word i) 8 a)
def api (b : Val) := b + 65 + 0x3a2df
def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 20, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + word offsets[i.val]! + word j.val) 1

def initial (s : Cpu) := s.mem.readSize .q (field s)

structure Boundary (r : Rights) (b : Val) (s : Cpu) : Prop where
  codeImage : ImageLoaded b s.mem
  entry : s.rip = b
  live : s.ms = none
  code : CodeRights r b
  targets : ∀ i ∈ offsets, canonical (b+word i) = true
  codeExtent : b.toNat + image.length ≤ 2^64
  apiCode : r.execute (api b) 6
  apiTarget : canonical (api b) = true
  alignedStack : s.regs.rsp.toNat % 16 = 8
  stackExtent : 96 ≤ s.regs.rsp.toNat
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  canonicalRet : canonical (ret s) = true
  externalReturn : ∀ off ∈ offsets, b + word off ≠ ret s
  retR : r.read s.regs.rsp 8
  context : s.regs.rdi.toNat + 8 ≤ 2^64
  aligned : s.regs.rdi.toNat % 8 = 0
  fieldR : r.read (field s) 8
  slot : ∀ i ∈ [32,40,48,56,64,72], r.read (frame s+word i) 8 ∧ r.write (frame s+word i) 8
  nativeStack : r.read (link s) 8 ∧ r.write (link s) 8 ∧ r.write (frame s) 32
  separate : ∀ a, privateBytes s a → ¬Region b image.length a ∧ ¬Region s.regs.rsp 8 a ∧ ¬Region (api b) 6 a
  independent : ∀ a, privateBytes s a → ¬Region s.regs.rdi 8 a

/-- Requirements at the named WS2_32 import, after CALL pushed its return PC. -/
structure Ready (r : Rights) (b : Val) (u : Cpu) (op : Request) : Prop where
  pc : u.rip = api b
  live : u.ms = none
  executable : r.execute u.rip 6
  stack : u.regs.rsp.toNat % 16 = 8
  extent : u.regs.rsp.toNat + 96 ≤ 2^64
  home : r.write (u.regs.rsp+8) 32
  returnRead : r.read u.regs.rsp 8
  socket : u.regs.rcx = op.socket
  command : u.regs.rdx = op.command
  argument : u.regs.r8 = u.regs.rsp+80
  length : u.regs.r9 = 4
  noOutput : u.mem.readSize .q (u.regs.rsp+40) = 0 ∧ u.mem.readSize .q (u.regs.rsp+48) = 0
  count : u.mem.readSize .q (u.regs.rsp+56) = u.regs.rsp+84
  synchronous : u.mem.readSize .q (u.regs.rsp+64) = 0 ∧ u.mem.readSize .q (u.regs.rsp+72) = 0
  argsRead : ∀ i ∈ [40,48,56,64,72], r.read (u.regs.rsp+word i) 8
  value : u.mem.readSize .q u.regs.r8 = op.mode
  readable : r.read u.regs.r8 8
  writable : r.write u.regs.r8 8
  resume : ret u = b+65

/-- Arbitrary volatile registers and API-owned outputs. Memory here projects
    the caller's address space, excluding private runtime storage. -/
structure Reply (u v : Cpu) (rc err : BitVec 32) (prior mode : Bool) (last : Option (BitVec 32)) : Prop where
  live : v.ms = none
  resume : v.rip = ret u
  stack : v.regs.rsp = u.regs.rsp+8
  keep : Kept u v
  context : v.regs.rdi = u.regs.rdi
  outcome : v.regs.rax.setWidth 32 = rc
  changes : ∀ a, ¬Region (u.regs.rsp+8) 32 a → ¬Region u.regs.r8 8 a → v.mem.read a = u.mem.read a
  setting : mode = if rc = 0 then false else prior
  error : last = if rc = 0 then none else some err

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := if i = 1 then some (s.regs.rdi,8) else if i = 19 then some (s.regs.rsp,8) else none
  let write := match i with
    | 13 => some (s.regs.rsp-8,8)
    | 6 => some (s.regs.rsp+32,8)
    | 7 => some (s.regs.rsp+40,8)
    | 8 => some (s.regs.rsp+56,8)
    | 9 => some (s.regs.rsp+64,8)
    | 10 => some (s.regs.rsp+72,8)
    | 12 => some (s.regs.rsp+48,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)


inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 20)
      (pc : s.rip = b + BitVec.ofNat 64 offsets[i.val]!)
      (live : s.ms = none)
      (fetched : fetch b s = some instructions[i.val]!)
      (grant : permits r (observationAt s i.val))
      (exec : ∀ j : Fin instructions[i.val]!.len, r.execute (s.rip + BitVec.ofNat 64 j.val) 1)
      (rest : Segment r b (step instructions[i.val]! s) es t) :
      Segment r b s (observationAt s i.val :: es) t

def Preserved (s t : Cpu) : Prop := Kept s t ∧ t.rip = ret s ∧
  t.regs.rsp = s.regs.rsp + 8 ∧ t.ms = none


def before (b : Val) (s : Cpu) : List Observation :=
  [⟨b,4,none,none⟩, ⟨b+4,3,some (field s,8),none⟩, ⟨b+7,5,none,none⟩, ⟨b+12,5,none,none⟩,
   ⟨b+17,6,none,none⟩, ⟨b+23,2,none,none⟩,
   ⟨b+25,5,none,some (frame s+32,8)⟩, ⟨b+30,5,none,some (frame s+40,8)⟩,
   ⟨b+35,5,none,some (frame s+56,8)⟩, ⟨b+40,5,none,some (frame s+64,8)⟩,
   ⟨b+45,5,none,some (frame s+72,8)⟩, ⟨b+50,5,none,none⟩,
   ⟨b+55,5,none,some (frame s+48,8)⟩, ⟨b+60,5,none,some (link s,8)⟩]

def after (b : Val) (s : Cpu) (rc : BitVec 32) : List Observation :=
  [⟨b+65,2,none,none⟩, ⟨b+67,5,none,none⟩, ⟨b+72,2,none,none⟩] ++
  (if rc = 0 then [⟨b+74,2,none,none⟩] else []) ++
  [⟨b+76,4,none,none⟩, ⟨b+80,1,some (s.regs.rsp,8),none⟩]

end Libp2p.ShellNoConnreset.X86_64
