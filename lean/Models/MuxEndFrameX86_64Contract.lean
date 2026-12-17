import Requirements.StreamRemoteFinX86_64Equal
import Requirements.StreamKillX86_64Equal
import Requirements.HeapFree
import Models.MuxEndFrameX86_64
import Requirements.MuxEndFrame
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.MuxEndFrame.X86_64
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
def pending (s : Cpu) (q : Request) := detach write (ptr s) q s.mem
def linked (b : Val) (s : Cpu) (q : Request) := write (pending s q) (frame s) (b+100)
def finLink (b : Val) (s : Cpu) (q : Request) := write (pending s q) (frame s) (b+93)
def nested (b : Val) (s : Cpu) (q : Request) :=
  { s.setReg .q .rsp (frame s) with mem := linked b s q, rip := b-4656 }
def result (b : Val) (s : Cpu) (q : Request) :=
  if matched q then StreamKill.X86_64.result (b-4656) (nested b s q) q.kill else
  if finish q then StreamRemoteFin.reference write (slot (ptr s) q) (actions s) q.fin (finLink b s q)
  else pending s q
def localBytes (s : Cpu) := Region (frame s) 16
def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 25, ∀ j : Fin instructions[i.val]!.len,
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
  donePC : canonical (base+100) = true
  invokePC : canonical (base+95) = true
  calleePC : canonical (base-4656) = true
  finPC : canonical (base-77168) = true
  resumePC : canonical (base+93) = true
  actionSpan : (actions s).toNat + q.kill.failure.extent ≤ 2^64
  actionAlign : (actions s).toNat % 8 = 0
  requestSpan : (arg s).toNat + 192 ≤ 2^64
  requestAlign : (arg s).toNat % 8 = 0
  stateSpan : (ptr s).toNat + q.extent ≤ 2^64
  stateAlign : (ptr s).toNat % 8 = 0
  buffers : ∀ a, Region (ptr s) q.extent a → ¬Region (actions s) q.kill.failure.extent a
  stackApart : ∀ a, localBytes s a ∨ Region (frame s-80) 80 a →
    ¬Region (ptr s) q.extent a ∧ ¬Region (actions s) q.kill.failure.extent a
  separate : ∀ a, owned s q a → ¬Region base image.length a ∧
    ¬Region (arg s) 192 a ∧ ¬Region s.regs.rsp 8 a
  fieldApart : ∀ a, Region (conn (ptr s) q+1464) 8 a →
    ∀ p, p = arg s+184 ∨ p = conn (ptr s) q+1480 ∨ p = arg s → ¬Region p 8 a
  r0 : rights.read (arg s+176) 8
  w0 : rights.write (conn (ptr s) q+1464) 8
  r1 : rights.read (arg s+184) 8
  r2 : q.live ≠ 0 → rights.read (conn (ptr s) q+1480) 8
  r3 : finish q → rights.read (arg s) 8
  retR : rights.read s.regs.rsp 8
  linkW : matched q ∨ finish q → rights.write (frame s) 8
  finEntry : finish q → ∀ u : Cpu, u.rip = base-77168 → u.ms = none →
    ptr u = slot (ptr s) q → arg u = actions s → actions u = arg s+160 →
    u.regs.rsp = frame s → u.mem = finLink base s q → StreamRemoteFin.X86_64.Boundary rights (base-77168) u q.fin
  childEntry : matched q → ∀ u : Cpu, u.rip = base-4656 → u.ms = none → ptr u = ptr s → arg u = arg s → actions u = actions s →
    u.regs.rsp = frame s → u.mem = linked base s q → StreamKill.X86_64.Boundary rights (base-4656) u q.kill

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 1 => some (s.regs.rsi+176,8)
    | 5 => some (s.regs.rsi+184,8)
    | 8 => some (s.regs.r8+1480,8)
    | 13 => some (s.regs.rsi,8)
    | 24 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 4 => some (s.regs.r8+1464,8)
    | 19 | 21 => some (s.regs.rsp-8,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 25)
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

def path (q : Request) : List (Fin 25) :=
  [0,1,2,3,4,5,6,7] ++
    (if q.live = 0 then [] else [8,9,10] ++
      (if q.flags &&& 8 ≠ 0 then [21] else [11,12] ++
        (if q.flags &&& 4 = 0 then [] else [13,14,15,16,17,18,19])))

def event (b : Val) (s : Cpu) (q : Request) (i : Fin 25) : Observation :=
  let read := match i.val with
    | 1 => some (arg s+176,8)
    | 5 => some (arg s+184,8)
    | 8 => some (conn (ptr s) q+1480,8)
    | 13 => some (arg s,8)
    | 24 => some (s.regs.rsp,8)
    | _ => none
  let write := match i.val with
    | 4 => some (conn (ptr s) q+1464,8)
    | 19 | 21 => some (frame s,8)
    | _ => none
  ⟨b+word offsets[i.val]!,instructions[i.val]!.len,read,write⟩
def entry (b : Val) (s : Cpu) (q : Request) := (path q).map (event b s q)
def exitPath (b : Val) (s : Cpu) : List Observation :=
  [⟨b+100,2,none,none⟩,⟨b+102,4,none,none⟩,⟨b+106,1,some (s.regs.rsp,8),none⟩]
def resume (b : Word) (q : Request) : List Observation :=
  if finish q then [⟨b+93,2,none,none⟩] else []
def Run (r : Rights) (b : Val) (s t : Cpu) (q : Request) :=
  ∃ u v, Segment r b s (entry b s q) u ∧
    (if matched q then StreamKill.X86_64.Boundary r (b-4656) u q.kill ∧
    StreamKill.X86_64.Run r (b-4656) u v q.kill else
    if finish q then StreamRemoteFin.X86_64.Boundary r (b-77168) u q.fin ∧
    StreamRemoteFin.X86_64.Run r (b-77168) u v q.fin else u = v) ∧
    Segment r b v (resume b q ++ exitPath b s) t

end Libp2p.MuxEndFrame.X86_64
