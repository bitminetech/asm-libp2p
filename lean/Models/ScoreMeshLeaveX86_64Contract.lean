import Requirements.BehaviourPenaltyX86_64Equal
import Models.StreamResetX86_64Contract
import Models.ScoreMeshLeaveX86_64
import Requirements.ScoreMeshLeave
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.ScoreMeshLeave.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)

def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
def write (m : Mem) := m.writeSize .q
def read (m : Mem) := m.readSize .q

def owned (s : Cpu) (q : Request) (p : Word) :=
  charge .x86_64 q ∧ Region (s.regs.rdi+40) 8 p

def result (s : Cpu) (q : Request) :=
  applyUpdate .x86_64 q write s.regs.rdi s.mem

def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 27, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

structure Boundary (rights : Rights) (base : Val) (s : Cpu)
    (q : Request) : Prop where
  codeImage : ImageLoaded base s.mem
  entry : s.rip = base
  live : s.ms = none
  code : CodeRights rights base
  upper : base.toNat + 99 ≤ 2^64
  exitPC : canonical (base+96) = true
  buffers : Buffers s.regs.rdi s.regs.rsi s.regs.rdx s.regs.rcx
  fields : Inputs (read s.mem) s.regs.rdi s.regs.rsi s.regs.rdx s.regs.rcx q
  scoring : rights.read (s.regs.rcx) 8
  used : rights.read (s.regs.rsi) 8
  flags : rights.read (s.regs.rsi+8) 8
  member : rights.read (s.regs.rdi) 8
  now : rights.read (s.regs.rdx) 8
  graft : rights.read (s.regs.rdi+8) 8
  activation : rights.read (s.regs.rsi+408) 8
  deliveries : rights.read (s.regs.rdi+32) 8
  threshold : rights.read (s.regs.rsi+392) 8
  failure : rights.read (s.regs.rdi+40) 8
  writeFailure : rights.write (s.regs.rdi+40) 8
  rounding : mxcsrRC s.mxcsr = 0
  gradual : s.mxcsr &&& 0x8040#32 = 0
  masked : (s.mxcsr >>> 7) &&& 0x3f#32 = 0x3f#32
  alignedStack : s.regs.rsp.toNat % 16 = 8
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  separate : ∀ a, owned s q a → ¬Region base 99 a ∧
    ¬Region s.regs.rsp 8 a ∧ ¬Region (ret s) 1 a
  readReturn : rights.read s.regs.rsp 8
  canonicalRet : canonical (ret s) = true
  externalReturn : ∀ off ∈ offsets, base + BitVec.ofNat 64 off ≠ ret s

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 0 => some (s.regs.rcx,8)
    | 3 => some (s.regs.rsi,8)
    | 6 => some (s.regs.rsi+8,8)
    | 9 => some (s.regs.rdi,8)
    | 12 => some (s.regs.rdx,8)
    | 13 => some (s.regs.rdi+8,8)
    | 14 => some (s.regs.rsi+408,8)
    | 16 => some (s.regs.rdi+32,8)
    | 17 => some (s.regs.rsi+392,8)
    | 22 => some (s.regs.rdi+40,8)
    | 26 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 24 => some (s.regs.rdi+40,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 27)
      (pc : s.rip = b + BitVec.ofNat 64 offsets[i.val]!)
      (live : s.ms = none)
      (fetched : fetch b s = some instructions[i.val]!)
      (grant : permits r (observationAt s i.val))
      (exec : ∀ j : Fin instructions[i.val]!.len, r.execute (s.rip + BitVec.ofNat 64 j.val) 1)
      (rest : Segment r b (step instructions[i.val]! s) es t) :
      Segment r b s (observationAt s i.val :: es) t

def Footprint (s t : Cpu) (q : Request) : Prop :=
  ∀ a, ¬owned s q a → t.mem.read a = s.mem.read a

def saved (s : Cpu) := (s.regs.rbx,s.regs.rbp,s.regs.r12,s.regs.r13,s.regs.r14,s.regs.r15,
  s.fsBase,s.gsBase,((s.xmm.set .x0 0#128).set .x1 0#128),s.mmx)
def ABI (s t : Cpu) := t.rip = ret s ∧ t.regs.rsp = s.regs.rsp + 8 ∧ t.ms = none ∧ saved t = saved s


def events (b : Word) (s : Cpu) (q : Request) : List Observation := route .x86_64 q
  [⟨b,3,some (s.regs.rcx,8),none⟩, ⟨b+3,3,none,none⟩, ⟨b+6,2,none,none⟩]
  [⟨b+8,3,some (s.regs.rsi,8),none⟩, ⟨b+11,3,none,none⟩, ⟨b+14,2,none,none⟩]
  [⟨b+16,4,some (s.regs.rsi+8,8),none⟩, ⟨b+20,6,none,none⟩, ⟨b+26,2,none,none⟩]
  [⟨b+28,3,some (s.regs.rdi,8),none⟩, ⟨b+31,6,none,none⟩, ⟨b+37,2,none,none⟩]
  [⟨b+39,3,some (s.regs.rdx,8),none⟩, ⟨b+42,4,some (s.regs.rdi+8,8),none⟩, ⟨b+46,7,some (s.regs.rsi+408,8),none⟩, ⟨b+53,2,none,none⟩]
  [⟨b+55,5,some (s.regs.rdi+32,8),none⟩, ⟨b+60,8,some (s.regs.rsi+392,8),none⟩, ⟨b+68,4,none,none⟩, ⟨b+72,2,none,none⟩]
  [⟨b+74,4,none,none⟩, ⟨b+78,4,none,none⟩, ⟨b+82,5,some (s.regs.rdi+40,8),none⟩, ⟨b+87,4,none,none⟩, ⟨b+91,5,none,some (s.regs.rdi+40,8)⟩]
  [⟨b+96,2,none,none⟩, ⟨b+98,1,some (s.regs.rsp,8),none⟩]

def finalFlags (m : BitVec 32) (q : Request) : BitVec 32 :=
  if eligible q then
    let a := q.deliveries
    let b := q.threshold
    let cmp := m ||| SoftFloat.preFlags SoftFloat.binary64 false b a
    if Binary64.less .x86_64 a b then
      let d := SoftFloat.faddsub SoftFloat.binary64 0 true b a
      let sq := SoftFloat.fmul SoftFloat.binary64 0 d.1 d.1
      let sum := SoftFloat.faddsub SoftFloat.binary64 0 false sq.1 q.failure
      ((cmp ||| d.2) ||| sq.2) ||| sum.2
    else cmp
  else m

def Complete (s t : Cpu) (q : Request) :=
  ABI s t ∧ t.regs.rax = (reference .x86_64 q).1 ∧
  t.mem = result s q ∧ t.mxcsr = finalFlags s.mxcsr q

end Libp2p.ScoreMeshLeave.X86_64
