import Models.ScoreDecayX86_64Trace

namespace Libp2p.ScoreDecay.X86_64
open X86
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)

def localBytes (s : Cpu) := Region (frame s) 24
def scratch (s : Cpu) (a : Word) := localBytes s a ∨ Region (link s) 8 a
def edited (s : Cpu) (q : Request) (p : Word) :=
  ∃ j, Slot q j ∧ Region (ptr s+word j.counter) 8 p
def owned (s : Cpu) (q : Request) (p : Word) := scratch s p ∨ edited s q p
def view (s : Cpu) (m : Mem) : Store := fun n => read m (ptr s+word n)

def Footprint (s t : Cpu) (q : Request) : Prop :=
  ∀ a, ¬owned s q a → t.mem.read a = s.mem.read a


def Args (b : Word) (s t : Cpu) (q : Request) (e : Edge) (j : Job) : Prop :=
  Footprint s t q ∧ t.rip = decayBase b ∧ t.ms = none ∧ t.regs.rsp = link s ∧
  ret t = resume b e ∧ t.regs.rdi = ptr s+word j.counter ∧
  t.regs.rsi = ptr s+word j.factor ∧ t.regs.rdx = ptr s+976 ∧ Decay.X86_64.fpEnvironment t

def Preserved (s t : Cpu) :=
  t.rip = ret s ∧ t.regs.rsp = s.regs.rsp + 8 ∧ t.ms = none ∧
  t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧
  t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 ∧ t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15 ∧
  Decay.X86_64.fpEnvironment t ∧ Decay.X86_64.XmmKept s t

structure Boundary (r : Rights) (b : Val) (s : Cpu) (q : Request) (v : Store) : Prop where
  codeImage : ImageLoaded b s.mem
  extent : 64 ≤ b.toNat ∧ b.toNat + image.length ≤ 2^64
  entry : s.rip = b
  live : s.ms = none
  floating : Decay.X86_64.fpEnvironment s
  code : CodeRights r b
  childCode : ∀ off < Decay.X86_64.image.length, r.execute (decayBase b+word off) 1
  alignedStack : s.regs.rsp.toNat % 16 = 8
  stackSpace : 32 ≤ s.regs.rsp.toNat
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  canonicalRet : canonical (ret s) = true
  externalReturn : ∀ off ∈ offsets, b + word off ≠ ret s
  childCanonical : canonical (decayBase b) = true
  branches : ∀ off ∈ offsets, canonical (b+word off) = true
  stack : ∀ i, i+8 ≤ 24 → r.read (frame s+word i) 8 ∧ r.write (frame s+word i) 8
  linkW : r.write (link s) 8
  linkR : r.read (link s) 8
  returnR : r.read s.regs.rsp 8
  separate : ∀ a, owned s q a → ¬Region b image.length a ∧ ¬Region s.regs.rsp 8 a
  stateRights : ∀ i, i+8 ≤ q.extent → r.read (ptr s+word i) 8 ∧ r.write (ptr s+word i) 8
  exclusion : ∀ a, scratch s a ∨ Region (ptr s) q.extent a →
    ¬Region b image.length a ∧ ¬Region (decayBase b) Decay.X86_64.image.length a ∧ ¬Region s.regs.rsp 8 a
  valid : Valid q
  fields : Snapshot q v (view s s.mem)
  stateSpan : (ptr s).toNat + q.extent ≤ 2^64
  align : (ptr s).toNat % 8 = 0
  stackApart : ∀ a, scratch s a → ¬Region (ptr s) q.extent a
  loader : ∀ e : Edge, e.ok q → ∀ j ∈ e.work q, ∀ t, Args b s t q e j →
    Decay.X86_64.Entry (decayBase b) t

structure Child (b : Word) (s : Cpu) (e : Edge) (j : Job) (v : Store) (u w : Cpu) : Prop where
  entry : Decay.X86_64.Entry (decayBase b) u
  arg0 : u.regs.rdi = ptr s+word j.counter
  arg1 : u.regs.rsi = ptr s+word j.factor
  arg2 : u.regs.rdx = ptr s+976
  linkSlot : u.regs.rsp = link s
  back : ret u = resume b e
  counter : Decay.X86_64.counter u = v j.counter
  factor : Decay.X86_64.factor u = v j.factor
  threshold : Decay.X86_64.threshold u = v 976
  run : Decay.X86_64.Run (decayBase b) u w

def Piece (r : Rights) (b : Val) (s : Cpu) (q : Request) (e : Edge) (v : Store) (t u : Cpu) : Prop :=
  ∃ m, Segment r b t (traceAt b (ptr s) (frame s) q e) m ∧
    match e.work q with
    | [] => m = u
    | [j] => Child b s e j v m u
    | _ => False

def Run (r : Rights) (b : Val) (s : Cpu) (q : Request) (v : Store) (t : Cpu) :=
  Chain q decay (Piece r b s q) v s t (route q)

end Libp2p.ScoreDecay.X86_64
