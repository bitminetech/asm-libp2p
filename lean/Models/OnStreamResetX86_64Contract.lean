import Models.StreamResetX86_64Contract
import Models.OnStreamResetX86_64
import Requirements.OnStreamReset
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.OnStreamReset.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)


def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
def write (m : Mem) := m.writeSize .q
def read (m : Mem) := m.readSize .q
def frame (s : Cpu) := s.regs.rsp - 8
def link (s : Cpu) := frame s - 8
def bottom (s : Cpu) := link s - 32
def localBytes (s : Cpu) := Region (bottom s) 48
def stateBytes (s : Cpu) (q : Request) := Region s.regs.rdi q.row.extent
def owned (s : Cpu) (q : Request) (a : Val) := localBytes s a ∨ stateBytes s q a
def staged (b : Val) (s : Cpu) (q : Request) :=
  write (write s.mem (frame s) (word (OnStreamClose.slot q.row))) (link s) (b+87)
def seed (b : Val) (s : Cpu) (q : Request) : Cpu :=
  { s with regs := {s.regs with rsp := link s, rsi := frame s}, mem := staged b s q }
def result (b : Val) (s : Cpu) (q : Request) :=
  if selected q = 0 then s.mem else
    let u := seed b s q
    reference write (StreamReset.X86_64.marshal (b+400) u) s.regs.rdi q (StreamReset.X86_64.spills u q.reset)

def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 24, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

structure Boundary (rights : Rights) (base : Val) (s : Cpu)
    (q : Request) : Prop where
  valid : Valid q
  codeImage : ImageLoaded base s.mem
  entry : s.rip = base
  live : s.ms = none
  code : CodeRights rights base
  reset : StreamReset.X86_64.ImageLoaded (base+400) s.mem
  resetCode : StreamReset.X86_64.CodeRights rights (base+400)
  resetPC : canonical (base+400) = true
  returnPC : canonical (base+87) = true
  callee : HeapFree.X86_64.ImageLoaded (base+400-36400) s.mem
  leafCode : HeapFree.X86_64.CodeRights rights (base+400-36400)
  lower : 36400 ≤ (base+400).toNat
  canonicalLeaf : canonical (base+400-36400) = true
  canonicalNext : canonical (base+400+50) = true
  loopTarget : canonical (base+400+20) = true
  exitTarget : canonical (base+400+62) = true
  c77 : canonical (base+400-36400+77#64) = true
  c127 : canonical (base+400-36400+127#64) = true
  c130 : canonical (base+400-36400+130#64) = true
  c141 : canonical (base+400-36400+141#64) = true
  c161 : canonical (base+400-36400+161#64) = true
  c195 : canonical (base+400-36400+195#64) = true
  c198 : canonical (base+400-36400+198#64) = true
  upper : base.toNat + 496 ≤ 2^64
  fields : Inputs (read s.mem) s.regs.rdi s.regs.rsi q
  event : rights.read (s.regs.rsi+16) 8
  eventSpan : s.regs.rsi.toNat + 24 ≤ 2^64
  eventAlignment : s.regs.rsi.toNat % 8 = 0
  loads : ∀ i, i % 8 = 0 → i + 8 ≤ q.row.extent → rights.read (s.regs.rdi+word i) 8
  stores : ∀ i, HeapFree.Slot q.reset.heap i → rights.write (s.regs.rdi+word i) 8
  stateSpan : s.regs.rdi.toNat + q.row.extent ≤ 2^64
  stateAlignment : s.regs.rdi.toNat % 8 = 0
  alignedStack : s.regs.rsp.toNat % 16 = 8
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  space : 48 ≤ s.regs.rsp.toNat
  stack : ∀ i, i + 8 ≤ 48 → rights.read (bottom s+word i) 8 ∧ rights.write (bottom s+word i) 8
  disjoint : ∀ a, stateBytes s q a → ¬localBytes s a
  separate : ∀ a, owned s q a → ¬Region base image.length a ∧
    ¬Region (base+400) StreamReset.X86_64.image.length a ∧
    ¬Region (base+400-36400) HeapFree.X86_64.image.length a ∧
    ¬Region s.regs.rsi 24 a ∧ ¬Region s.regs.rsp 8 a ∧ ¬Region (ret s) 1 a
  readReturn : rights.read s.regs.rsp 8
  canonicalRet : canonical (ret s) = true
  externalReturn : ∀ off ∈ offsets, base + BitVec.ofNat 64 off ≠ ret s

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 1 => some (s.regs.rsi+16,8)
    | 3 => some (s.regs.rdi+1320,8)
    | 6 => some (s.regs.rdi+1312,8)
    | 7 => some (s.regs.rdi+s.regs.r9,8)
    | 13 => some (s.regs.rdi+s.regs.r9+32,8)
    | 15 => some (s.regs.rdi+s.regs.r9+24,8)
    | 23 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 18 => some (s.regs.rsp,8)
    | 20 => some (s.regs.rsp-8,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 24)
      (pc : s.rip = b + BitVec.ofNat 64 offsets[i.val]!)
      (live : s.ms = none)
      (fetched : fetch b s = some instructions[i.val]!)
      (grant : permits r (observationAt s i.val))
      (exec : ∀ j : Fin instructions[i.val]!.len, r.execute (s.rip + BitVec.ofNat 64 j.val) 1)
      (rest : Segment r b (step instructions[i.val]! s) es t) :
      Segment r b s (observationAt s i.val :: es) t

def Kept (s t : Cpu) : Prop :=
  t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧
  t.regs.r13 = s.regs.r13 ∧ t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15 ∧
  t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧ t.xmm = s.xmm ∧ t.mxcsr = s.mxcsr ∧ t.mmx = s.mmx

def Preserved (s t : Cpu) : Prop := Kept s t ∧ t.rip = ret s ∧
  t.regs.rsp = s.regs.rsp + 8 ∧ t.ms = none


def Footprint (s t : Cpu) (q : Request) : Prop :=
  ∀ a, ¬owned s q a → t.mem.read a = s.mem.read a

end Libp2p.OnStreamReset.X86_64
