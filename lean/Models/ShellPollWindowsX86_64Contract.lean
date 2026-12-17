import Models.ShellPollWindowsX86_64
import Models.PeerReleaseX86_64Contract

namespace Libp2p.ShellPollWindows.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)

def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
def frame (s : Cpu) := s.regs.rsp - 56
def link (s : Cpu) := frame s - 8
def delay (b : Val) := b + 42 + 0x3a606

def Kept (s t : Cpu) : Prop :=
  t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧
  t.regs.r13 = s.regs.r13 ∧ t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15 ∧
  t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧
  t.mxcsr &&& 0xffffffc0#32 = s.mxcsr &&& 0xffffffc0#32

def privateBytes (s : Cpu) (a : Val) :=
  Region (link s) 8 a ∨ Region (frame s) 32 a ∨ Region (frame s+32) 8 a ∨ Region (frame s+40) 8 a
def api (b : Val) := b + 28 + 0x3a354
def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 18, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + word offsets[i.val]! + word j.val) 1

def countPtr (s : Cpu) := s.regs.rsi
def timeoutPtr (s : Cpu) := s.regs.rdx
def output (s : Cpu) := s.regs.rcx
def initial (s : Cpu) := request (s.regs.rdi) (s.mem.readSize .q (countPtr s))
  (s.mem.readSize .q (timeoutPtr s))
def records (op : Request) (a : Word) := Region op.array (16*op.count.toNat) a
def owned (s : Cpu) (a : Word) :=
  privateBytes s a ∨ changed (initial s) a ∨ Region (output s) 8 a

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
  stackExtent : 64 ≤ s.regs.rsp.toNat
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  canonicalRet : canonical (ret s) = true
  externalReturn : ∀ off ∈ offsets, b + word off ≠ ret s
  retR : r.read s.regs.rsp 8
  wellFormed : Input (initial s)
  wordPtr : ∀ p ∈ [countPtr s,timeoutPtr s,output s], p.toNat % 8 = 0 ∧ p.toNat + 8 ≤ 2^64
  sources : ∀ p ∈ [countPtr s,timeoutPtr s], ∀ a, Region p 8 a → ¬owned s a
  outFree : ∀ a, Region (output s) 8 a → ¬privateBytes s a ∧ ¬records (initial s) a
  recordFree : ∀ a, records (initial s) a → ¬privateBytes s a
  delayCode : r.execute (delay b) 6
  delayTarget : canonical (delay b) = true
  countR : r.read (countPtr s) 8
  timeoutR : r.read (timeoutPtr s) 8
  outW : r.write (output s) 8
  arrayR : r.read (initial s).array (16*(initial s).count.toNat)
  arrayW : r.write (initial s).array (16*(initial s).count.toNat)
  ptrSlot : r.read (frame s+32) 8 ∧ r.write (frame s+32) 8
  timeSlot : r.read (frame s+40) 8 ∧ r.write (frame s+40) 8
  nativeStack : r.read (link s) 8 ∧ r.write (link s) 8 ∧ r.write (frame s) 32
  separate : ∀ a, owned s a → ¬Region b image.length a ∧ ¬Region s.regs.rsp 8 a ∧
    ¬Region (api b) 6 a ∧ ¬Region (delay b) 6 a

structure CallReady (r : Rights) (u : Cpu) (dest resumePC : Word) : Prop where
  pc : u.rip = dest
  live : u.ms = none
  executable : r.execute u.rip 6
  stack : u.regs.rsp.toNat % 16 = 8
  extent : u.regs.rsp.toNat + 64 ≤ 2^64
  home : r.write (u.regs.rsp+8) 32
  returnRead : r.read u.regs.rsp 8
  resume : ret u = resumePC

structure Ready (r : Rights) (b : Word) (s u : Cpu) (op : Request) : Prop
    extends CallReady r u (api b) (b+28) where
  array : u.regs.rcx = op.array
  count : u.regs.rdx = op.count
  timeout : u.regs.r8 = op.timeout
  valid : Input op
  readable : r.read op.array (16*op.count.toNat)
  writable : r.write op.array (16*op.count.toNat)
  descriptors : ∀ a, records op a → u.mem.read a = s.mem.read a

def DelayReady (r : Rights) (b : Word) (u : Cpu) (ms : Word) :=
  CallReady r u (delay b) (b+42) ∧ u.regs.rcx = ms

structure Native (u v : Cpu) (writesAt : Word → Prop) : Prop where
  live : v.ms = none
  resume : v.rip = ret u
  stack : v.regs.rsp = u.regs.rsp+8
  keep : Kept u v
  changes : ∀ a, ¬Region (u.regs.rsp+8) 32 a → ¬writesAt a → v.mem.read a = u.mem.read a

structure Reply (u v : Cpu) (op : Request) (rc : BitVec 32) : Prop extends
    Native u v (changed op) where
  outcome : v.regs.rax.setWidth 32 = rc
  valid : Answer op rc (v.mem.readSize .q)

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 3 => some (s.regs.rdx,8)
    | 5 => some (s.regs.rsi,8)
    | 9 => some (s.regs.rsp+40,8)
    | 13 => some (s.regs.rsp+32,8)
    | 17 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 1 => some (s.regs.rsp+32,8)
    | 4 => some (s.regs.rsp+40,8)
    | 6 | 10 => some (s.regs.rsp-8,8)
    | 14 => some (s.regs.rcx,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)


inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 18)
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
  [⟨b,4,none,none⟩, ⟨b+4,5,none,some (frame s+32,8)⟩, ⟨b+9,3,none,none⟩,
   ⟨b+12,3,some (timeoutPtr s,8),none⟩, ⟨b+15,5,none,some (frame s+40,8)⟩,
   ⟨b+20,3,some (countPtr s,8),none⟩, ⟨b+23,5,none,some (link s,8)⟩]

def fallback (b : Val) (s : Cpu) : List Observation :=
  [⟨b+28,2,none,none⟩,⟨b+30,2,none,none⟩,⟨b+32,5,some (frame s+40,8),none⟩,
   ⟨b+37,5,none,some (link s,8)⟩]

def after (b : Val) (s : Cpu) (waited : Bool) : List Observation :=
  (if waited then [⟨b+42,2,none,none⟩] else [⟨b+28,2,none,none⟩,⟨b+30,2,none,none⟩]) ++
  [⟨b+44,2,none,none⟩,⟨b+46,5,some (frame s+32,8),none⟩,
   ⟨b+51,3,none,some (output s,8)⟩,⟨b+54,2,none,none⟩,
   ⟨b+56,4,none,none⟩,⟨b+60,1,some (s.regs.rsp,8),none⟩]

end Libp2p.ShellPollWindows.X86_64
