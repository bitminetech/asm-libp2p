import Models.ShellWsaEndX86_64
import Models.PeerReleaseX86_64Contract

namespace Libp2p.ShellWsaEnd.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)

def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
def frame (s : Cpu) := s.regs.rsp - 40
def link (s : Cpu) := frame s - 8
def field (s : Cpu) := s.regs.rdi + 72

def Kept (s t : Cpu) : Prop :=
  t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧
  t.regs.r13 = s.regs.r13 ∧ t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15 ∧
  t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧
  t.mxcsr &&& 0xffffffc0#32 = s.mxcsr &&& 0xffffffc0#32

def privateBytes (s : Cpu) (a : Val) :=
  Region (link s) 8 a ∨ Region (frame s) 32 a
def owned (s : Cpu) (a : Val) := privateBytes s a ∨ Region (field s) 8 a
def api (b : Val) := b + 16 + 0x3a4a0
def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 11, ∀ j : Fin instructions[i.val]!.len,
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
  stackExtent : 48 ≤ s.regs.rsp.toNat
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  canonicalRet : canonical (ret s) = true
  externalReturn : ∀ off ∈ offsets, b + word off ≠ ret s
  retR : r.read s.regs.rsp 8
  context : s.regs.rdi.toNat + 80 ≤ 2^64
  aligned : s.regs.rdi.toNat % 8 = 0
  valid : initial s = 0 ∨ initial s = 1
  fieldR : r.read (field s) 8
  fieldW : r.write (field s) 8
  nativeStack : r.read (link s) 8 ∧ r.write (link s) 8 ∧ r.write (frame s) 32
  separate : ∀ a, owned s a → ¬Region b image.length a ∧ ¬Region s.regs.rsp 8 a ∧ ¬Region (api b) 6 a
  independent : ∀ a, privateBytes s a → ¬Region s.regs.rdi 80 a

/-- Requirements at the named WS2_32 import, after CALL pushed its return PC. -/
structure Ready (r : Rights) (b : Val) (u : Cpu) : Prop where
  pc : u.rip = api b
  live : u.ms = none
  executable : r.execute u.rip 6
  stack : u.regs.rsp.toNat % 16 = 8
  extent : u.regs.rsp.toNat + 40 ≤ 2^64
  home : r.write (u.regs.rsp+8) 32
  returnRead : r.read u.regs.rsp 8
  resume : ret u = b+16

/-- Arbitrary volatile registers and API-owned outputs. Memory here projects
    the caller's address space, excluding private runtime storage. -/
structure Reply (u v : Cpu) (rc : BitVec 32) (refs refs' : Nat) : Prop where
  live : v.ms = none
  resume : v.rip = ret u
  stack : v.regs.rsp = u.regs.rsp+8
  keep : Kept u v
  context : v.regs.rdi = u.regs.rdi
  outcome : v.regs.rax.setWidth 32 = rc
  changes : ∀ a, ¬Region (u.regs.rsp+8) 32 a → v.mem.read a = u.mem.read a
  released : refs' = if rc = 0 then refs-1 else refs

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := if i = 1 then some (s.regs.rdi+72,8) else if i = 10 then some (s.regs.rsp,8) else none
  let write := match i with
    | 3 => some (s.regs.rsp-8,8)
    | 7 => some (s.regs.rdi+72,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)


inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 11)
      (pc : s.rip = b + BitVec.ofNat 64 offsets[i.val]!)
      (live : s.ms = none)
      (fetched : fetch b s = some instructions[i.val]!)
      (grant : permits r (observationAt s i.val))
      (exec : ∀ j : Fin instructions[i.val]!.len, r.execute (s.rip + BitVec.ofNat 64 j.val) 1)
      (rest : Segment r b (step instructions[i.val]! s) es t) :
      Segment r b s (observationAt s i.val :: es) t

def Preserved (s t : Cpu) : Prop := Kept s t ∧ t.rip = ret s ∧
  t.regs.rsp = s.regs.rsp + 8 ∧ t.ms = none


def prefixTrace (b : Val) (s : Cpu) : List Observation :=
  [⟨b,4,none,none⟩, ⟨b+4,5,some (field s,8),none⟩, ⟨b+9,2,none,none⟩]

def exitTrace (b : Val) (s : Cpu) : List Observation :=
  [⟨b+35,4,none,none⟩, ⟨b+39,1,some (s.regs.rsp,8),none⟩]

def skipped (b : Val) (s : Cpu) :=
  prefixTrace b s ++ [⟨b+33,2,none,none⟩] ++ exitTrace b s

def before (b : Val) (s : Cpu) :=
  prefixTrace b s ++ [⟨b+11,5,none,some (link s,8)⟩]

def after (b : Val) (s : Cpu) (rc : BitVec 32) : List Observation :=
  [⟨b+16,2,none,none⟩, ⟨b+18,5,none,none⟩, ⟨b+23,2,none,none⟩] ++
  (if rc = 0 then [⟨b+25,8,none,some (field s,8)⟩, ⟨b+33,2,none,none⟩] else []) ++
  exitTrace b s

end Libp2p.ShellWsaEnd.X86_64
