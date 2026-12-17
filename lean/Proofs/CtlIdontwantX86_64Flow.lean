import Models.CtlIdontwantX86_64Trace
import Proofs.CtlIdontwantX86_64Parse
import Proofs.CtlIdontwantX86_64Laws
namespace Libp2p.CtlIdontwant.X86_64
open PbNext (Word word Byte source byteAt Fits Valid Stage Block Label Step Path Response empty invalid scalarResult addByte)
open PbNext (wideZero wideLow nextIndex nextShift nextByte)
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 9500000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}

open SeenFind (AtByte)
variable {left head : Word} {o : Response}

def Pending (b : Word) (s t : Cpu) (q : Request) (m : Mem) (pc cursor x len : Word) :=
  t.regs.rax = ring s ∧ Frame s t q ∧ t.rip = b+pc ∧ t.regs.rdx = cursor ∧
  t.regs.rcx = x ∧ t.regs.r8 = len ∧ t.mem = m ∧ Kept s t

def Notice (b : Word) (s t : Cpu) (q : Request) (m : Mem) (o : Response) :=
  Pending b s t q m 396 o.next o.value o.length ∧ t.regs.r11 = o.key

def Waiting (b : Word) (s t : Cpu) (q : Request) (m : Mem) (pc cursor : Word) :=
  t.regs.rax = ring s ∧ Frame s t q ∧ t.rip = b+pc ∧ t.regs.rdx = cursor ∧ t.mem = m ∧ Kept s t

def Copying (b : Word) (s t : Cpu) (q : Request) (m : Mem) (pc cursor x len dst : Word) :=
  Pending b s t q m pc cursor x len ∧ t.regs.r10 = dst

def Header (b : Word) (s t : Cpu) (q : Request) (m : Mem) (o : Response) (head : Word) :=
  Copying b s t q m 458 o.next o.value o.length (entry (ring s) head) ∧
  t.regs.r9 = bump q head

def Review (b : Word) (s t : Cpu) (_q : Request) (m : Mem) :=
  t.rip = b+42 ∧ t.regs.rax = ring s ∧ ptr t = ptr s ∧ arg t = arg s ∧
  t.ms = none ∧ t.regs.rsp = s.regs.rsp ∧ t.mem = m ∧ Kept s t

def ExitAt (b : Word) (s t : Cpu) (m : Mem) :=
  t.rip = b+529 ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp ∧ t.mem = m ∧ Kept s t

theorem runPhase {xs : List (Fin 133)} {es : List Observation} {post : Cpu → Prop}
    (e : Boundary r b s q) (h : Located b t xs ∧ trace t xs = es ∧
      (∀ x ∈ es, permits r x) ∧ post (roll t xs)) :
    ∃ u, Segment r b t es u ∧ post u := by
  obtain ⟨l,tr,ok,fin⟩ := h
  have run := l.run e.code (by rw [tr];exact ok)
  rw [tr] at run
  exact ⟨_,run,fin⟩


end Libp2p.CtlIdontwant.X86_64
