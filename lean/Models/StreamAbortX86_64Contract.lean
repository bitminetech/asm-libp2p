import Requirements.StreamResetX86_64Equal
import Requirements.HeapFree
import Models.StreamAbortX86_64
import Requirements.StreamAbort
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.StreamAbort.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)


def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
def write (m : Mem) := m.writeSize .q
def read (m : Mem) := m.readSize .q
abbrev ptr (s : Cpu) := s.regs.rdi
abbrev arg (s : Cpu) := s.regs.rsi
abbrev actions (s : Cpu) := s.regs.rdx
def frame (s : Cpu) := s.regs.rsp - 8 - 8
def pending (s : Cpu) (q : Request) := emit write (actions s) q s.mem
def linked (b : Val) (s : Cpu) (q : Request) := write (pending s q) (frame s) (b+153)
def nested (b : Val) (s : Cpu) (q : Request) :=
  { s.setReg .q .rsp (frame s) with mem := linked b s q, rip := b+160 }
def result (b : Val) (s : Cpu) (q : Request) := StreamReset.X86_64.result (b+160) (nested b s q) q.reset
def localBytes (s : Cpu) := Region (frame s) 16
def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 43, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

def owned (s : Cpu) (q : Request) (a : Val) :=
  localBytes s a ∨ Region (actions s) q.failure.extent a ∨
  Region (ptr s) q.reset.heap.extent a ∨ Region (frame s-32) 32 a

structure Boundary (rights : Rights) (base : Val) (s : Cpu) (q : Request) : Prop where
  valid : Valid q
  codeImage : ImageLoaded base s.mem
  entry : s.rip = base
  live : s.ms = none
  code : CodeRights rights base
  alignedStack : s.regs.rsp.toNat % 16 = 8
  stackSpace : 48 ≤ s.regs.rsp.toNat
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  fields : Inputs (read s.mem) (ptr s) (arg s) (actions s) q
  canonicalRet : canonical (ret s) = true
  externalReturn : ∀ off ∈ offsets, base + word off ≠ ret s
  c75 : canonical (base+75) = true
  c130 : canonical (base+130) = true
  c148 : canonical (base+148) = true
  c160 : canonical (base+160) = true
  actionSpan : (actions s).toNat + q.failure.extent ≤ 2^64
  actionAlign : (actions s).toNat % 8 = 0
  requestSpan : (arg s).toNat + 24 ≤ 2^64
  requestAlign : (arg s).toNat % 8 = 0
  stateSpan : (ptr s).toNat + q.reset.heap.extent ≤ 2^64
  stateAlign : (ptr s).toNat % 8 = 0
  buffers : ∀ a, Region (ptr s) q.reset.heap.extent a → ¬Region (actions s) q.failure.extent a
  stackApart : ∀ a, localBytes s a ∨ Region (frame s-32) 32 a →
    ¬Region (ptr s) q.reset.heap.extent a ∧ ¬Region (actions s) q.failure.extent a
  separate : ∀ a, owned s q a → ¬Region base image.length a ∧
    ¬Region (arg s) 24 a ∧ ¬Region s.regs.rsp 8 a
  slotR : rights.read (arg s) 8
  flagsR : rights.read (ptr s+slot q+24) 8
  kindR : rights.read (ptr s+slot q+32) 8
  sizeR : rights.read (actions s) 8
  offsetR : rights.read (actions s+8) 8
  countR : rights.read (actions s+16) 8
  handleR : rights.read (arg s+8) 8
  targetR : rights.read (ptr s+slot q+352) 8
  tagR : rights.read (ptr s+slot q+48) 8
  reasonR : rights.read (arg s+16) 8
  retR : rights.read (s.regs.rsp) 8
  reasonW : ¬room q < 32 → rights.write (actions s+cursor q+24) 8
  countW : ¬room q < 24 → rights.write (actions s+16) 8
  sizeW : ¬room q < 24 → rights.write (actions s+cursor q) 8
  kindW : ¬room q < 24 → rights.write (actions s+cursor q+8) 8
  valueW : ¬room q < 24 → rights.write (actions s+cursor q+16) 8
  linkW : rights.write (frame s) 8
  resetEntry : ∀ u : Cpu, u.rip = base+160 → u.ms = none → ptr u = ptr s → arg u = arg s →
    u.regs.rsp = frame s → u.mem = linked base s q → StreamReset.X86_64.Boundary rights (base+160) u q.reset

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 1 => some (s.regs.rsi,8)
    | 3 => some (s.regs.rcx+24,8)
    | 4 => some (s.regs.rcx+32,8)
    | 5 => some (s.regs.rdx,8)
    | 6 => some (s.regs.rdx+8,8)
    | 7 => some (s.regs.rdx+16,8)
    | 17 => some (s.regs.rsi+8,8)
    | 25 => some (s.regs.rcx+352,8)
    | 31 => some (s.regs.rcx+48,8)
    | 30 => some (s.regs.rsi+16,8)
    | 42 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 32 => some (s.regs.r9+24,8)
    | 36 => some (s.regs.rdx+16,8)
    | 37 => some (s.regs.r9,8)
    | 38 => some (s.regs.r9+8,8)
    | 39 => some (s.regs.r9+16,8)
    | 40 => some (s.regs.rsp-8,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 43)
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

def path (q : Request) : List (Fin 43) :=
  [0,1,2,3,4,5,6,7,8,9,10,11,12] ++
    (if q.kind = 3 then
      [13,14] ++ (if flags q &&& 128 = 0 then [] else
        [15,16] ++ (if room q < 24 then [] else [17,18,19,20,35,36,37,38,39]))
    else
      [21,22] ++ (if q.kind = 0 then
        [23,24] ++ (if flags q &&& 1 = 0 then [] else
          [25,26,27] ++ (if q.target = 3 then
            [28,29] ++ (if room q < 32 then [] else [30,31,32,33,34,35,36,37,38,39])
          else []))
      else [])) ++ [40]

def event (b : Val) (s : Cpu) (q : Request) (i : Fin 43) : Observation :=
  let read := match i.val with
    | 1 => some (arg s,8)
    | 3 => some (ptr s+slot q+24,8)
    | 4 => some (ptr s+slot q+32,8)
    | 5 => some (actions s,8)
    | 6 => some (actions s+8,8)
    | 7 => some (actions s+16,8)
    | 17 => some (arg s+8,8)
    | 25 => some (ptr s+slot q+352,8)
    | 31 => some (ptr s+slot q+48,8)
    | 30 => some (arg s+16,8)
    | 42 => some (s.regs.rsp,8)
    | _ => none
  let write := match i.val with
    | 32 => some (actions s+cursor q+24,8)
    | 36 => some (actions s+16,8)
    | 37 => some (actions s+cursor q,8)
    | 38 => some (actions s+cursor q+8,8)
    | 39 => some (actions s+cursor q+16,8)
    | 40 => some (frame s,8)
    | _ => none
  ⟨b+word offsets[i.val]!,instructions[i.val]!.len,read,write⟩
def entry (b : Val) (s : Cpu) (q : Request) := (path q).map (event b s q)
def exitPath (b : Val) (s : Cpu) : List Observation :=
  [⟨b+153,4,none,none⟩,⟨b+157,1,some (s.regs.rsp,8),none⟩]
def events (b : Val) (s : Cpu) (q : Request) :=
  entry b s q ++ StreamReset.X86_64.events (b+160) (nested b s q) q.reset ++ exitPath b s

def Run (r : Rights) (b : Val) (s t : Cpu) (q : Request) :=
  ∃ u v, Segment r b s (entry b s q) u ∧ StreamReset.X86_64.Run r (b+160) u v q.reset ∧
    Segment r b v (exitPath b s) t

end Libp2p.StreamAbort.X86_64
