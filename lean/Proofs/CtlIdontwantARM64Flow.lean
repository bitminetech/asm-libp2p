import Models.CtlIdontwantARM64Trace
import Proofs.CtlIdontwantARM64Parse
import Proofs.CtlIdontwantARM64Laws
namespace Libp2p.CtlIdontwant.ARM64
open PbNext (Word word Byte source byteAt Fits Valid Stage Block Label Step Path Response empty invalid scalarResult addByte)
open PbNext (wideZero wideLow nextIndex nextShift nextByte)
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 9500000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}


open SeenFind (AtByte)
variable {left head : Word} {o : Response}

def Pending (b : Word) (s t : State) (q : Request) (m : Memory) (pc cursor x len : Word) :=
  (r64 t .x2) = ring s ∧ Frame s t q ∧ t.pc = b+pc ∧ (r64 t .x3) = cursor ∧
  (r64 t .x4) = x ∧ (r64 t .x5) = len ∧ t.mem = m ∧ Kept s t

def Notice (b : Word) (s t : State) (q : Request) (m : Memory) (o : Response) :=
  Pending b s t q m 376 o.next o.value o.length ∧ (r64 t .x9) = o.key

def Waiting (b : Word) (s t : State) (q : Request) (m : Memory) (pc cursor : Word) :=
  (r64 t .x2) = ring s ∧ Frame s t q ∧ t.pc = b+pc ∧ (r64 t .x3) = cursor ∧ t.mem = m ∧ Kept s t

def Copying (b : Word) (s t : State) (q : Request) (m : Memory) (pc cursor x len dst : Word) :=
  Pending b s t q m pc cursor x len ∧ (r64 t .x8) = dst

def Header (b : Word) (s t : State) (q : Request) (m : Memory) (o : Response) (head : Word) :=
  Copying b s t q m 440 o.next o.value o.length (entry (ring s) head) ∧
  (r64 t .x6) = bump q head

def Review (b : Word) (s t : State) (_q : Request) (m : Memory) :=
  t.pc = b+36 ∧ (r64 t .x2) = ring s ∧ ptr t = ptr s ∧ arg t = arg s ∧
  t.status = .Running ∧ t.mem = m ∧ Kept s t

def ExitAt (b : Word) (s t : State) (m : Memory) :=
  t.pc = b+512 ∧ t.status = .Running ∧ t.mem = m ∧ Kept s t

theorem runPhase {xs : List (Fin 130)} {es : List Observation} {post : State → Prop}
    (h : Located b t xs ∧ trace b t xs = es ∧
      post (roll b t xs)) :
    ∃ u, Segment b t es u ∧ post u := by
  obtain ⟨l,tr,fin⟩ := h
  have run := l.run
  rw [tr] at run
  exact ⟨_,run,fin⟩


end Libp2p.CtlIdontwant.ARM64
