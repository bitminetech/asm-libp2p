import Models.QFinNotifyX86_64Contract
import Models.StreamResetX86_64Contract
import Models.QFinX86_64
import Requirements.QFin
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.QFin.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)

def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
def write (m : Mem) := m.writeSize .q
def read (m : Mem) := m.readSize .q
def owned (s : Cpu) (q : Request) (p : Word) :=
  hit q ∧ (Region (record s.regs.rdi q+24) 8 p ∨ Region (s.regs.rsi+16) 8 p ∨
    (StreamRemoteFin.fits (fin q) ∧
      (Region (StreamRemoteFin.dest s.regs.rsi (fin q)) 8 p ∨
       Region (StreamRemoteFin.dest s.regs.rsi (fin q)+8) 8 p ∨
       Region (StreamRemoteFin.dest s.regs.rsi (fin q)+16) 8 p)))

def result (s : Cpu) (q : Request) := reference write s.regs.rdi s.regs.rsi q s.mem

def Ready (base : Word) (s t : Cpu) (q : Request) :=
  t.mem = s.mem ∧ t.rip = base+81 ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp ∧
  t.regs.rdi = record s.regs.rdi q ∧ t.regs.rsi = s.regs.rsi ∧
  t.regs.r10 = token q ∧ QFinNotify.X86_64.Kept s t

def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 23, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

structure Boundary (rights : Rights) (base : Val) (s : Cpu)
    (q : Request) : Prop where
  valid : Valid q
  codeImage : ImageLoaded base s.mem
  entry : s.rip = base
  live : s.ms = none
  code : CodeRights rights base
  upper : base.toNat + 210 ≤ 2^64
  c71 : canonical (base+71) = true
  c74 : canonical (base+74) = true
  fields : Inputs (read s.mem) (fun x => (s.mem.readSize .d x).truncate 32) s.regs.rdi s.regs.rdx q
  stateSpan : s.regs.rdi.toNat + q.extent ≤ 2^64
  stateAlign : s.regs.rdi.toNat % 8 = 0
  actionSpan : s.regs.rsi.toNat + q.size ≤ 2^64
  actionAlign : s.regs.rsi.toNat % 8 = 0
  eventSpan : s.regs.rdx.toNat + 24 ≤ 2^64
  eventAlign : s.regs.rdx.toNat % 8 = 0
  buffers : ∀ x, Region s.regs.rdi q.extent x → ¬Region s.regs.rsi q.size x
  borrowed : ∀ x, Region s.regs.rdx 24 x → ¬Region s.regs.rdi q.extent x ∧ ¬Region s.regs.rsi q.size x
  handle : rights.read (s.regs.rdx+16) 8
  count : rights.read (s.regs.rdi+1320) 8
  mapField : rights.read (s.regs.rdi+1488) 8
  mapIndex : hasKey q → rights.read (QFin.entry s.regs.rdi q) 4
  startField : rights.read (s.regs.rdi+1312) 8
  header : hasKey q → mapped q → rights.read (record s.regs.rdi q) 8
  streamID : hasKey q → mapped q → rights.read (record s.regs.rdi q+16) 8
  bodyImage : QFinNotify.X86_64.ImageLoaded (base+81) s.mem
  notify : hit q → ∀ t, Ready base s t q →
    QFinNotify.X86_64.Boundary rights (base+81) t (fin q)
  alignedStack : s.regs.rsp.toNat % 16 = 8
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  separate : ∀ a, owned s q a → ¬Region base 210 a ∧
    ¬Region s.regs.rsp 8 a ∧ ¬Region (ret s) 1 a
  readReturn : rights.read s.regs.rsp 8
  canonicalRet : canonical (ret s) = true
  externalReturn : ∀ off ∈ offsets, base + BitVec.ofNat 64 off ≠ ret s

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 0 => some (s.regs.rdx+16,8)
    | 2 => some (s.regs.rdi+1320,8)
    | 5 => some (s.regs.rdi+1488,8)
    | 7 => some (s.regs.rax+s.regs.rcx*4,4)
    | 11 => some (s.regs.rdi+1312,8)
    | 13 => some (s.regs.rdi,8)
    | 17 => some (s.regs.rdi+16,8)
    | 20 => some (s.regs.rsp,8)
    | _ => none
  let write : Option (Val × Nat) := none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 23)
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

def visits (b : Word) (s : Cpu) (q : Request) : List Observation := route q
  [⟨b,4,some (s.regs.rdx+16,8),none⟩, ⟨b+4,2,none,none⟩, ⟨b+6,7,some (s.regs.rdi+1320,8),none⟩, ⟨b+13,3,none,none⟩, ⟨b+16,2,none,none⟩]
  [⟨b+18,7,some (s.regs.rdi+1488,8),none⟩, ⟨b+25,3,none,none⟩, ⟨b+28,3,some (entry s.regs.rdi q,4),none⟩, ⟨b+31,3,none,none⟩, ⟨b+34,2,none,none⟩]
  [⟨b+36,7,none,none⟩, ⟨b+43,7,some (s.regs.rdi+1312,8),none⟩, ⟨b+50,3,none,none⟩, ⟨b+53,3,some (record s.regs.rdi q,8),none⟩, ⟨b+56,3,none,none⟩, ⟨b+59,4,none,none⟩, ⟨b+63,2,none,none⟩]
  [⟨b+65,4,some (record s.regs.rdi q+16,8),none⟩, ⟨b+69,2,none,none⟩]
  [⟨b+71,2,none,none⟩, ⟨b+73,1,some (s.regs.rsp,8),none⟩]
  [⟨b+74,4,none,none⟩, ⟨b+78,3,none,none⟩]

def body (b : Word) (s : Cpu) (q : Request) :=
  QFinNotify.X86_64.events (b+81) (s.setReg .q .rdi (record s.regs.rdi q)) (fin q)

def events (b : Word) (s : Cpu) (q : Request) :=
  visits b s q ++ if hit q then body b s q else []

def Run (r : Rights) (b : Word) (s t : Cpu) (q : Request) :=
  ∃ u, Segment r b s (visits b s q) u ∧
    if hit q then QFinNotify.X86_64.Segment r (b+81) u (body b s q) t else t = u

end Libp2p.QFin.X86_64
