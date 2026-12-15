import Models.StreamResetX86_64Contract
import Models.OnConnectedX86_64
import Requirements.OnConnected
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.OnConnected.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)

def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
def write (m : Mem) := m.writeSize .q
def read (m : Mem) := m.readSize .q
def owned (s : Cpu) (q : Request) (a : Word) :=
  commit q ∧ (Region (record s.regs.rdi q) 8 a ∨ Region ((record s.regs.rdi q)+8) 8 a ∨
    Region ((record s.regs.rdi q)+152) 8 a ∨ Region ((record s.regs.rdi q)+1624) 8 a ∨
    Region (dest (record s.regs.rdi q) q) 28 a)

def result (s : Cpu) (q : Request) := reference write Mem.write s.regs.rdi q s.mem

def booked (s : Cpu) (q : Request) := book write (record s.regs.rdi q) q s.mem

def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 41, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

structure Boundary (rights : Rights) (base : Val) (s : Cpu)
    (q : Request) : Prop where
  valid : Valid q
  codeImage : ImageLoaded base s.mem
  entry : s.rip = base
  live : s.ms = none
  code : CodeRights rights base
  upper : base.toNat + 168 ≤ 2^64
  c139 : canonical (base+139) = true
  c159 : canonical (base+159) = true
  c165 : canonical (base+165) = true
  fields : Inputs (read s.mem) s.mem.read s.regs.rdi s.regs.rsi s.regs.rdx q
  stateSpan : s.regs.rdi.toNat + extent q ≤ 2^64
  stateAlign : s.regs.rdi.toNat % 8 = 0
  tableSpan : s.regs.rsi.toNat + 32 ≤ 2^64
  tableAlign : s.regs.rsi.toNat % 8 = 0
  eventSpan : s.regs.rdx.toNat + 24 ≤ 2^64
  eventAlign : s.regs.rdx.toNat % 8 = 0
  buffers : ∀ a, Region s.regs.rdi (extent q) a → ¬Region s.regs.rsi 32 a
  borrowed : ∀ a, Region s.regs.rdx 24 a → ¬Region s.regs.rdi (extent q) a ∧ ¬Region s.regs.rsi 32 a
  handle : rights.read (s.regs.rdx+16) 8
  count : rights.read (s.regs.rdi+1304) 8
  startField : rights.read (s.regs.rdi+1296) 8
  header : inTable q → rights.read ((record s.regs.rdi q)) 8
  flags : inTable q → rights.read ((record s.regs.rdi q)+8) 8
  used : inTable q → rights.read ((record s.regs.rdi q)+152) 8
  headerW : commit q → rights.write ((record s.regs.rdi q)) 8
  flagsW : commit q → rights.write ((record s.regs.rdi q)+8) 8
  usedW : commit q → rights.write ((record s.regs.rdi q)+152) 8
  rawW : commit q → rights.write ((record s.regs.rdi q)+1624) 8
  frameR : ∀ i < 28, rights.read (address s.regs.rsi i) 1
  frameW : commit q → ∀ i < 28, rights.write (address (dest (record s.regs.rdi q) q) i) 1
  alignedStack : s.regs.rsp.toNat % 16 = 8
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  separate : ∀ a, owned s q a → ¬Region base image.length a ∧
    ¬Region s.regs.rsp 8 a ∧ ¬Region (ret s) 1 a
  readReturn : rights.read s.regs.rsp 8
  canonicalRet : canonical (ret s) = true
  externalReturn : ∀ off ∈ offsets, base + BitVec.ofNat 64 off ≠ ret s

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 0 => some (s.regs.rdx+16,8)
    | 2 => some (s.regs.rdi+1304,8)
    | 5 => some (s.regs.rdi+1296,8)
    | 7 => some (s.regs.rdi,8)
    | 14 => some (s.regs.rdi+8,8)
    | 17 => some (s.regs.rdi+152,8)
    | 33 => some (s.regs.rsi+s.regs.rdx,1)
    | 38 | 40 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 22 => some (s.regs.rdi,8)
    | 24 => some (s.regs.rdi+8,8)
    | 26 => some (s.regs.rdi+152,8)
    | 27 => some (s.regs.rdi+1624,8)
    | 34 => some (s.regs.r9+s.regs.rdx,1)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 41)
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

def copying (b src dst : Val) (i : Nat) : Nat → List Observation
  | 0 => [⟨b+139,3,none,none⟩,⟨b+142,2,none,none⟩]
  | n+1 => [⟨b+139,3,none,none⟩,⟨b+142,2,none,none⟩,⟨b+144,5,some (address src i,1),none⟩,
      ⟨b+149,4,none,some (address dst i,1)⟩,⟨b+153,4,none,none⟩,⟨b+157,2,none,none⟩] ++
      copying b src dst (i+1) n

def finish (b : Word) (s : Cpu) : List Observation := [⟨b+165,2,none,none⟩, ⟨b+167,1,some (s.regs.rsp,8),none⟩]

def start (b : Word) (s : Cpu) (q : Request) : List Observation :=
  [⟨b,4,some (s.regs.rdx+16,8),none⟩, ⟨b+4,3,none,none⟩, ⟨b+7,7,some (s.regs.rdi+1304,8),none⟩, ⟨b+14,6,none,none⟩] ++
    if inTable q then
      [⟨b+20,7,none,none⟩, ⟨b+27,7,some (s.regs.rdi+1296,8),none⟩, ⟨b+34,3,none,none⟩, ⟨b+37,3,some ((record s.regs.rdi q),8),none⟩, ⟨b+40,4,none,none⟩, ⟨b+44,5,none,none⟩, ⟨b+49,4,none,none⟩, ⟨b+53,3,none,none⟩, ⟨b+56,3,none,none⟩, ⟨b+59,2,none,none⟩] ++
      if dialing q then
        [⟨b+61,4,some ((record s.regs.rdi q)+8,8),none⟩, ⟨b+65,6,none,none⟩, ⟨b+71,2,none,none⟩] ++
        if tcp q then
          [⟨b+73,7,some ((record s.regs.rdi q)+152,8),none⟩, ⟨b+80,7,none,none⟩, ⟨b+87,2,none,none⟩] ++
          if fits q then [⟨b+89,3,none,none⟩, ⟨b+92,3,none,none⟩, ⟨b+95,3,none,some ((record s.regs.rdi q),8)⟩, ⟨b+98,4,none,none⟩, ⟨b+102,4,none,some ((record s.regs.rdi q)+8,8)⟩, ⟨b+106,4,none,none⟩, ⟨b+110,7,none,some ((record s.regs.rdi q)+152,8)⟩, ⟨b+117,7,none,some ((record s.regs.rdi q)+1624,8)⟩, ⟨b+124,8,none,none⟩, ⟨b+132,5,none,none⟩, ⟨b+137,2,none,none⟩]
          else [⟨b+159,5,none,none⟩, ⟨b+164,1,some (s.regs.rsp,8),none⟩]
        else finish b s
      else finish b s
    else finish b s

def events (b : Word) (s : Cpu) (q : Request) : List Observation :=
  start b s q ++ if commit q then
    copying b s.regs.rsi (dest (record s.regs.rdi q) q) 0 28 ++ finish b s else []

def Run (r : Rights) (b : Word) (s t : Cpu) (q : Request) :=
  Segment r b s (events b s q) t

end Libp2p.OnConnected.X86_64
