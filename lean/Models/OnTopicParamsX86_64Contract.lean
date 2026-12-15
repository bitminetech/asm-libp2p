import Models.TopicGetScanX86_64Contract
import Models.StreamResetX86_64Contract
import Models.OnTopicParamsX86_64
import Requirements.OnTopicParams
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.OnTopicParams.X86_64
open X86
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)


def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
def write (m : Mem) := m.writeSize .q
def read (m : Mem) := m.readSize .q
def writable (s : Cpu) (q : Request) (x : Word) :=
  ∃ i < q.entries.length, let row := record s.regs.rdi q i
    x = row ∨ x = row+8 ∨ ∃ j < 55, x = row+16+displacement j

def owned (s : Cpu) (q : Request) (a : Word) :=
  Region s.regs.rdx 8 a ∨ ∃ x, writable s q x ∧ Region x 8 a

def result (s : Cpu) (q : Request) := reference write s.regs.rdi s.regs.rdx q s.mem

def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 35, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

structure Boundary (rights : Rights) (base : Val) (s : Cpu)
    (q : Request) : Prop where
  scan : TopicGet.Scan.X86_64.Boundary rights (base-95) s q.toRequest
  codeImage : ImageLoaded base s.mem
  code : CodeRights rights base
  extent : (base-95).toNat + 220 ≤ 2^64
  source : ∀ j < 55, rights.read (s.regs.rsi + displacement j) 8
  writes : ∀ x, writable s q x → rights.write x 8
  key : KeyAt (s.mem.readSize .q) s.regs.rsi q
  separate : ∀ a, owned s q a → ¬Region base image.length a ∧ ¬Region s.regs.rsp 8 a ∧
    ¬Region (base-95) 95 a ∧ ¬Region (ret s) 1 a
  outside : ∀ i ∈ offsets, base + word i ≠ ret s
  branch18 : canonical (base+18) = true
  branch43 : canonical (base+43) = true
  branch52 : canonical (base+52) = true
  branch75 : canonical (base+75) = true
  branch96 : canonical (base+96) = true
  branch102 : canonical (base+102) = true
  flags : FlagsAt (s.mem.readSize .q) s.regs.rdi q
  readFlags : ∀ i < q.entries.length, rights.read (record s.regs.rdi q i+8) 8
  startTable : 2008 ≤ q.table
  keySpan : s.regs.rsi.toNat + 440 ≤ 2^64
  disjoint : ∀ x, Region s.regs.rdi q.extent x → ¬Region s.regs.rsi 440 x
  borrowed : ∀ x, owned s q x → ¬Region s.regs.rsi 440 x
  keyApart : ∀ j < 55, ∀ x, Region (s.regs.rsi+displacement j) 8 x → ¬owned s q x

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 29 => some (s.regs.r8+8,8)
    | 7 => some (s.regs.r8,8)
    | 21 => some (s.regs.rsi+s.regs.rcx,8)
    | 28 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 16 => some (s.regs.r8,8)
    | 18 | 31 => some (s.regs.r8+8,8)
    | 22 => some (s.regs.r8+s.regs.rcx,8)
    | 26 => some (s.regs.rdx,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 35)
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

def testTrace (b : Word) : List Observation :=
  [⟨b,4,none,none⟩, ⟨b+4,2,none,none⟩]

def missTrace (b : Word) : List Observation :=
  [⟨b+6,7,none,none⟩, ⟨b+13,3,none,none⟩, ⟨b+16,2,none,none⟩]

def limitTrace (b : Word) : List Observation :=
  [⟨b+18,3,none,none⟩, ⟨b+21,2,none,none⟩]

def probeTrace (b p : Word) : List Observation :=
  [⟨b+23,3,some (p,8),none⟩, ⟨b+26,3,none,none⟩, ⟨b+29,2,none,none⟩]

def advanceTrace (b : Word) : List Observation :=
  [⟨b+31,7,none,none⟩, ⟨b+38,3,none,none⟩, ⟨b+41,2,none,none⟩]

def fullTrace (b : Word) : List Observation :=
  [⟨b+43,7,none,none⟩, ⟨b+50,2,none,none⟩]

def markTrace (b p : Word) : List Observation :=
  [⟨b+52,5,none,none⟩, ⟨b+57,3,none,some (p,8)⟩, ⟨b+60,5,none,none⟩, ⟨b+65,4,none,some (p+8,8)⟩, ⟨b+69,4,none,none⟩, ⟨b+73,2,none,none⟩]

def copyTrace (b src p : Word) (i : Nat) : List Observation :=
  [⟨b+75,4,some (src+displacement i,8),none⟩, ⟨b+79,4,none,some (p+16+displacement i,8)⟩, ⟨b+83,4,none,none⟩, ⟨b+87,7,none,none⟩, ⟨b+94,2,none,none⟩]

def finishTrace (b out sp : Word) : List Observation :=
  [⟨b+96,3,none,some (out,8)⟩, ⟨b+99,2,none,none⟩, ⟨b+101,1,some (sp,8),none⟩]

def updateTrace (b p : Word) : List Observation :=
  [⟨b+102,4,some (p+8,8),none⟩,⟨b+106,4,none,none⟩,⟨b+110,4,none,some (p+8,8)⟩,
    ⟨b+114,4,none,none⟩,⟨b+118,5,none,none⟩,⟨b+123,2,none,none⟩]

def copies (b src p : Word) (i : Nat) : Nat → List Observation
  | 0 => []
  | n+1 => copyTrace b src p i ++ copies b src p (i+1) n

def walk (b src p : Word) : List Entry → List Observation
  | [] => limitTrace b ++ fullTrace b
  | e :: es => limitTrace b ++ probeTrace b p ++
      if e.used then advanceTrace b ++ walk b src (p+456) es
      else markTrace b p ++ copies b src p 0 55

def events (b : Word) (s : Cpu) (q : Request) : List Observation :=
  testTrace b ++ (if search q = sentinel then
    missTrace b ++ walk b s.regs.rsi (record s.regs.rdi q 0) q.entries else
    updateTrace b (record s.regs.rdi q (search q).toNat) ++
      copies b s.regs.rsi (record s.regs.rdi q (search q).toNat) 38 17) ++
    finishTrace b s.regs.rdx s.regs.rsp

def searchEvents (b : Word) (s : Cpu) (q : Request) :=
  TopicGet.Scan.X86_64.headerTrace (b-95) s.regs.rdi s.regs.rsi ++
    TopicGet.Scan.X86_64.loopTrace (b-95) (TopicFind.proposal s.regs.rsi q.toRequest) (record s.regs.rdi q 0)
      (TopicFind.name q.toRequest) q.entries

def Run (r : Rights) (b : Word) (s t : Cpu) (q : Request) :=
  ∃ m, TopicGet.Scan.X86_64.Segment r (b-95) (ret s) s (searchEvents b s q) m ∧
    Segment r b m (events b s q) t

end Libp2p.OnTopicParams.X86_64
