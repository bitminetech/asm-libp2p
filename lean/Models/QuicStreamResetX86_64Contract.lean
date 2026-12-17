import Requirements.StreamKillX86_64Equal
import Requirements.HeapFree
import Models.QuicStreamResetX86_64
import Requirements.QuicStreamReset
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.QuicStreamReset.X86_64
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
def pending (s : Cpu) (q : Request) := notify write (ptr s) q s.mem
def linked (b : Val) (s : Cpu) (q : Request) := write (pending s q) (frame s) (b+142)
def nested (b : Val) (s : Cpu) (q : Request) :=
  { s.setReg .q .rsp (frame s) with mem := linked b s q, rip := b-5232 }
def result (b : Val) (s : Cpu) (q : Request) :=
  if matched q then StreamKill.X86_64.result (b-5232) (nested b s q) q.kill else s.mem
def localBytes (s : Cpu) := Region (frame s) 16
def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 38, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

def owned (s : Cpu) (q : Request) (a : Val) :=
  localBytes s a ∨ Region (actions s) q.kill.failure.extent a ∨
  Region (ptr s) q.extent a ∨ Region (frame s-80) 80 a

structure Boundary (rights : Rights) (base : Val) (s : Cpu) (q : Request) : Prop where
  valid : Valid q
  codeImage : ImageLoaded base s.mem
  entry : s.rip = base
  live : s.ms = none
  code : CodeRights rights base
  alignedStack : s.regs.rsp.toNat % 16 = 8
  stackSpace : 96 ≤ s.regs.rsp.toNat
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  source : Source (read s.mem) (fun p => (s.mem.readSize .d p).setWidth 32) (ptr s) q
  fields : Inputs (read s.mem) (ptr s) (arg s) q
  canonicalRet : canonical (ret s) = true
  externalReturn : ∀ off ∈ offsets, base + word off ≠ ret s
  donePC : canonical (base+142) = true
  invokePC : canonical (base+137) = true
  calleePC : canonical (base-5232) = true
  actionSpan : (actions s).toNat + q.kill.failure.extent ≤ 2^64
  actionAlign : (actions s).toNat % 8 = 0
  requestSpan : (arg s).toNat + 216 ≤ 2^64
  requestAlign : (arg s).toNat % 8 = 0
  stateSpan : (ptr s).toNat + q.extent ≤ 2^64
  stateAlign : (ptr s).toNat % 8 = 0
  buffers : ∀ a, Region (ptr s) q.extent a → ¬Region (actions s) q.kill.failure.extent a
  stackApart : ∀ a, localBytes s a ∨ Region (frame s-80) 80 a →
    ¬Region (ptr s) q.extent a ∧ ¬Region (actions s) q.kill.failure.extent a
  separate : ∀ a, owned s q a → ¬Region base image.length a ∧
    ¬Region (arg s) 216 a ∧ ¬Region s.regs.rsp 8 a
  r0 : rights.read (ptr s+1320) 8
  r1 : rights.read (arg s+184) 8
  r2 : q.key < q.count → rights.read (arg s+192) 8
  r3 : q.key < q.count → q.index < q.count → rights.read (arg s+200) 8
  r4 : q.key < q.count → q.index < q.count → q.live ≠ 0 → rights.read (arg s+208) 8
  r5 : q.key < q.count → q.index < q.count → q.live ≠ 0 → rights.read (arg s+176) 8
  r6 : matched q → rights.read (ptr s+1504) 8
  r7 : matched q → rights.read (atList (ptr s) q) 8
  r8 : matched q → rights.read (atList (ptr s) q+16) 8
  w0 : matched q → ¬space q < 56 → rights.write (atList (ptr s) q+16) 8
  w1 : matched q → ¬space q < 56 → rights.write (dest (ptr s) q) 8
  w2 : matched q → ¬space q < 56 → rights.write (dest (ptr s) q+8) 8
  w3 : matched q → ¬space q < 56 → rights.write (dest (ptr s) q+16) 8
  w4 : matched q → ¬space q < 56 → rights.write (dest (ptr s) q+24) 8
  retR : rights.read (s.regs.rsp) 8
  linkW : matched q → rights.write (frame s) 8
  childEntry : matched q → ∀ u : Cpu, u.rip = base-5232 → u.ms = none → ptr u = ptr s → arg u = arg s → actions u = actions s →
    u.regs.rsp = frame s → u.mem = linked base s q → StreamKill.X86_64.Boundary rights (base-5232) u q.kill

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 1 => some (s.regs.rdi+1320,8)
    | 2 => some (s.regs.rsi+184,8)
    | 5 => some (s.regs.rsi+192,8)
    | 8 => some (s.regs.rsi+200,8)
    | 11 => some (s.regs.rsi+208,8)
    | 12 => some (s.regs.rsi+176,8)
    | 15 => some (s.regs.rdi+1504,8)
    | 17 => some (s.regs.r9,8)
    | 18 => some (s.regs.r9+16,8)
    | 37 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 26 => some (s.regs.r9+16,8)
    | 28 => some (s.regs.r8,8)
    | 30 => some (s.regs.r8+8,8)
    | 31 => some (s.regs.r8+16,8)
    | 33 => some (s.regs.r8+24,8)
    | 34 => some (s.regs.rsp-8,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 38)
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

def path (q : Request) : List (Fin 38) :=
  [0,1,2,3,4] ++
    (if q.key < q.count then [5,6,7] ++
      (if q.index < q.count then [8,9,10] ++
        (if q.live = 0 then [] else [11,12,13,14] ++
          (if q.id = q.event.stream then [15,16,17,18,19,20,21] ++
            (if space q < 56 then [] else [22,23,24,25,26,27,28,29,30,31,32,33]) ++ [34]
          else []))
      else [])
    else [])

def event (b : Val) (s : Cpu) (q : Request) (i : Fin 38) : Observation :=
  let read := match i.val with
    | 1 => some (ptr s+1320,8)
    | 2 => some (arg s+184,8)
    | 5 => some (arg s+192,8)
    | 8 => some (arg s+200,8)
    | 11 => some (arg s+208,8)
    | 12 => some (arg s+176,8)
    | 15 => some (ptr s+1504,8)
    | 17 => some (atList (ptr s) q,8)
    | 18 => some (atList (ptr s) q+16,8)
    | 37 => some (s.regs.rsp,8)
    | _ => none
  let write := match i.val with
    | 26 => some (atList (ptr s) q+16,8)
    | 28 => some (dest (ptr s) q,8)
    | 30 => some (dest (ptr s) q+8,8)
    | 31 => some (dest (ptr s) q+16,8)
    | 33 => some (dest (ptr s) q+24,8)
    | 34 => some (frame s,8)
    | _ => none
  ⟨b+word offsets[i.val]!,instructions[i.val]!.len,read,write⟩
def entry (b : Val) (s : Cpu) (q : Request) := (path q).map (event b s q)
def exitPath (b : Val) (s : Cpu) : List Observation :=
  [⟨b+142,2,none,none⟩,⟨b+144,4,none,none⟩,⟨b+148,1,some (s.regs.rsp,8),none⟩]
def Run (r : Rights) (b : Val) (s t : Cpu) (q : Request) :=
  ∃ u v, Segment r b s (entry b s q) u ∧
    (if matched q then StreamKill.X86_64.Boundary r (b-5232) u q.kill ∧
    StreamKill.X86_64.Run r (b-5232) u v q.kill else u = v) ∧
    Segment r b v (exitPath b s) t

end Libp2p.QuicStreamReset.X86_64
