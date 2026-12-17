import Models.ShellFcntlX86_64Contract
import Models.ShellPrepareX86_64
import Models.PeerReleaseX86_64Contract

namespace Libp2p.ShellPrepare.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)

def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
def Kept (s t : Cpu) : Prop :=
  t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧
  t.regs.r13 = s.regs.r13 ∧ t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15 ∧
  t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧
  t.mxcsr &&& 0xffffffc0#32 = s.mxcsr &&& 0xffffffc0#32

def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 32, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + word offsets[i.val]! + word j.val) 1

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 7 | 15 | 31 => some (s.regs.rsp,8)
    | 8 | 16 | 27 => some (s.regs.rsp+8,8)
    | 9 | 17 => some (s.regs.rcx,8)
    | 21 => some (s.regs.rdi,8)
    | _ => none
  let write := match i with
    | 1 => some (s.regs.rsp,8)
    | 2 => some (s.regs.rsp+8,8)
    | 6 | 14 | 25 => some (s.regs.rsp-8,8)
    | 28 => some (s.regs.rcx,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)


inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 32)
      (pc : s.rip = b + BitVec.ofNat 64 offsets[i.val]!)
      (live : s.ms = none)
      (fetched : fetch b s = some instructions[i.val]!)
      (grant : permits r (observationAt s i.val))
      (exec : ∀ j : Fin instructions[i.val]!.len, r.execute (s.rip + BitVec.ofNat 64 j.val) 1)
      (rest : Segment r b (step instructions[i.val]! s) es t) :
      Segment r b s (observationAt s i.val :: es) t

def Preserved (s t : Cpu) : Prop := Kept s t ∧ t.rip = ret s ∧
  t.regs.rsp = s.regs.rsp + 8 ∧ t.ms = none

def frame (s : Cpu) := s.regs.rsp-24
def link (s : Cpu) := frame s-8
def requestPtr (s : Cpu) := s.regs.rdi
def output (s : Cpu) := s.regs.rsi
def api (b : Word) := b+121
def child (b : Word) := b-48
def body (s : Cpu) (a : Word) := Region (frame s) 8 a ∨ Region (frame s+8) 8 a
def nested (s : Cpu) (a : Word) := Region (link s-8-8) 8 a ∨ Region (link s-8) 8 a
def scratch (s : Cpu) (a : Word) := nested s a ∨ Region (link s) 8 a
def privateBytes (s : Cpu) (a : Word) := body s a ∨ scratch s a
def owned (s : Cpu) (a : Word) := privateBytes s a ∨ Region (output s) 8 a
def inputs (s : Cpu) := [requestPtr s,requestPtr s+8,requestPtr s+16,requestPtr s+24,requestPtr s+32]
def fd (s : Cpu) := s.mem.readSize .q (requestPtr s)
def command (s : Cpu) (first : Bool) := requestPtr s + (if first then 8 else 24)
def value (s : Cpu) (first : Bool) := requestPtr s + (if first then 16 else 32)
def resume (b : Word) (first : Bool) := b + (if first then 29 else 59)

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
  stackExtent : 48 ≤ s.regs.rsp.toNat
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  canonicalRet : canonical (ret s) = true
  externalReturn : ∀ off ∈ offsets, b + word off ≠ ret s
  retR : r.read s.regs.rsp 8
  placement : 48 ≤ b.toNat
  childCode : ShellFcntl.X86_64.ImageLoaded (child b) s.mem
  childRights : ShellFcntl.X86_64.CodeRights r (child b)
  childApi : r.execute (ShellFcntl.X86_64.api (child b)) 5
  childTargets : ∀ i ∈ ShellFcntl.X86_64.offsets, canonical (child b+word i) = true
  childApiTarget : canonical (ShellFcntl.X86_64.api (child b)) = true
  outside : ∀ first, ∀ i ∈ ShellFcntl.X86_64.offsets, child b + word i ≠ resume b first
  layout : ∀ p ∈ output s :: inputs s, p.toNat % 8 = 0 ∧ p.toNat+8 ≤ 2^64
  extent : (requestPtr s).toNat + 40 ≤ 2^64
  commands : s.mem.readSize .q (requestPtr s+8) = 4 ∧ s.mem.readSize .q (requestPtr s+16) = 4 ∧
    s.mem.readSize .q (requestPtr s+24) = 2 ∧ s.mem.readSize .q (requestPtr s+32) = 1
  sources : ∀ p ∈ inputs s, ∀ a, Region p 8 a → ¬owned s a
  outFree : ∀ a, Region (output s) 8 a → ¬privateBytes s a
  stackFree : ∀ a, body s a → ¬scratch s a
  args : ∀ p ∈ inputs s, r.read p 8
  optionRead : r.read (requestPtr s+32) 4
  outR : r.read (output s) 8
  outW : r.write (output s) 8
  stack : ∀ p ∈ [frame s,frame s+8,link s,link s-8,link s-8-8], r.read p 8 ∧ r.write p 8
  linkFree : ∀ a, Region (link s) 8 a → ¬nested s a
  separate : ∀ a, owned s a → ¬Region b image.length a ∧ ¬Region s.regs.rsp 8 a ∧ ¬Region (api b) 5 a
  childFree : ∀ a, owned s a → ¬Region (child b) ShellFcntl.X86_64.image.length a ∧
    ¬Region (ShellFcntl.X86_64.api (child b)) 5 a

end Libp2p.ShellPrepare.X86_64
