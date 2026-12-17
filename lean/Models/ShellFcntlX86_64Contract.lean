import Models.ShellFcntlX86_64
import Models.PeerReleaseX86_64Contract

namespace Libp2p.ShellFcntl.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)

def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
def frame (s : Cpu) := s.regs.rsp - 8
def link (s : Cpu) := frame s - 8
def socketPtr (s : Cpu) := s.regs.rdi

def Kept (s t : Cpu) : Prop :=
  t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧
  t.regs.r13 = s.regs.r13 ∧ t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15 ∧
  t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧
  t.mxcsr &&& 0xffffffc0#32 = s.mxcsr &&& 0xffffffc0#32

def privateBytes (s : Cpu) (a : Val) :=
  Region (link s) 8 a ∨ Region (frame s) 8 a
def api (b : Val) := b + 40
def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 13, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + word offsets[i.val]! + word j.val) 1

def commandPtr (s : Cpu) := s.regs.rsi
def valuePtr (s : Cpu) := s.regs.rdx
def output (s : Cpu) := s.regs.rcx
def initial (s : Cpu) := request (s.mem.readSize .q (socketPtr s))
  (s.mem.readSize .q (commandPtr s)) (s.mem.readSize .q (valuePtr s))
def owned (s : Cpu) (a : Word) := privateBytes s a ∨ Region (output s) 8 a

structure Boundary (r : Rights) (b : Val) (s : Cpu) : Prop where
  codeImage : ImageLoaded b s.mem
  entry : s.rip = b
  live : s.ms = none
  code : CodeRights r b
  targets : ∀ i ∈ offsets, canonical (b+word i) = true
  codeExtent : b.toNat + image.length + 5 ≤ 2^64
  apiCode : r.execute (api b) 5
  apiTarget : canonical (api b) = true
  alignedStack : s.regs.rsp.toNat % 16 = 8
  stackExtent : 16 ≤ s.regs.rsp.toNat
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  canonicalRet : canonical (ret s) = true
  externalReturn : ∀ off ∈ offsets, b + word off ≠ ret s
  retR : r.read s.regs.rsp 8
  command : Setter (initial s)
  wordPtr : ∀ p ∈ [socketPtr s,commandPtr s,valuePtr s,output s], p.toNat % 8 = 0 ∧ p.toNat + 8 ≤ 2^64
  sources : ∀ p ∈ [socketPtr s,commandPtr s,valuePtr s], ∀ a, Region p 8 a → ¬owned s a
  outFree : ∀ a, Region (output s) 8 a → ¬privateBytes s a
  socketR : r.read (socketPtr s) 8
  commandR : r.read (commandPtr s) 8
  valueR : r.read (valuePtr s) 8
  outW : r.write (output s) 8
  slot : r.read (frame s) 8 ∧ r.write (frame s) 8
  nativeStack : r.read (link s) 8 ∧ r.write (link s) 8
  separate : ∀ a, owned s a → ¬Region b image.length a ∧ ¬Region s.regs.rsp 8 a ∧ ¬Region (api b) 5 a

structure Ready (r : Rights) (b : Word) (u : Cpu) (op : Request) : Prop where
  pc : u.rip = api b
  live : u.ms = none
  executable : r.execute u.rip 5
  stack : u.regs.rsp.toNat % 16 = 8
  extent : u.regs.rsp.toNat + 16 ≤ 2^64
  descriptor : u.regs.rdi = op.descriptor
  command : u.regs.rsi = op.command
  variadic : u.regs.rdx = op.value ∧ u.regs.rax = 0
  valid : Setter op
  returnRead : r.read u.regs.rsp 8
  resume : ret u = b+24

structure Reply (u v : Cpu) (rc err : BitVec 32) (op : Request) (prior mode : ShellFcntl.Flags)
    (last : Option (BitVec 32)) : Prop where
  live : v.ms = none
  resume : v.rip = ret u
  stack : v.regs.rsp = u.regs.rsp+8
  keep : Kept u v
  outcome : v.regs.rax.setWidth 32 = rc
  changes : v.mem = u.mem
  code : rc = 0 ∨ rc = 0xffffffff
  setting : mode = if rc = 0 then
    (if op.command = 4 then {prior with nonblock := true} else {prior with closeOnExec := true}) else prior
  error : last = if rc = 0 then none else some err

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 2 => some (s.regs.rdi,8)
    | 3 => some (s.regs.rsi,8)
    | 4 => some (s.regs.rdx,8)
    | 8 | 12 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 1 => some (s.regs.rsp,8)
    | 6 => some (s.regs.rsp-8,8)
    | 9 => some (s.regs.rcx,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)


inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 13)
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
  [⟨b,4,none,none⟩, ⟨b+4,4,none,some (frame s,8)⟩, ⟨b+8,3,some (socketPtr s,8),none⟩,
   ⟨b+11,3,some (commandPtr s,8),none⟩, ⟨b+14,3,some (valuePtr s,8),none⟩,
   ⟨b+17,2,none,none⟩, ⟨b+19,5,none,some (link s,8)⟩]

def after (b : Val) (s : Cpu) : List Observation :=
  [⟨b+24,2,none,none⟩,⟨b+26,4,some (frame s,8),none⟩,
   ⟨b+30,3,none,some (output s,8)⟩,⟨b+33,2,none,none⟩,
   ⟨b+35,4,none,none⟩,⟨b+39,1,some (s.regs.rsp,8),none⟩]

end Libp2p.ShellFcntl.X86_64
