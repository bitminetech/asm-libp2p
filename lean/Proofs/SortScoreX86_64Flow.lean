import Proofs.OnStreamCloseX86_64Ready
import Proofs.PeerEvictX86_64Setup
import Models.SortScoreX86_64Trace
import Proofs.SortScoreX86_64Data
namespace Libp2p.SortScore.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request} {m n : Mem}

theorem below (a b : Val) (f : Flags) :
    Cc.eval .b (Flags.sub .q a b f) = decide (a < b) := by
  rw [PeerEvict.X86_64.carry]; rfl

theorem aboveEq (a b : Val) (f : Flags) :
    Cc.eval .ae (Flags.sub .q a b f) = !decide (a < b) := by
  change (!Cc.eval .b (Flags.sub .q a b f)) = _
  rw [below]

theorem runPhase {xs : List (Fin 62)} {es : List Observation} {post : Cpu → Prop}
    (e : Boundary r b s q) (h : Located b t xs ∧ trace t xs = es ∧
      (∀ x ∈ es, permits r x) ∧ post (roll t xs)) :
    ∃ u, Segment r b t es u ∧ post u := by
  obtain ⟨l,tr,ok,fin⟩ := h
  have run := l.run e.code (by rw [tr];exact ok)
  rw [tr] at run
  exact ⟨_,run,fin⟩


def Frame (b : Word) (s t : Cpu) (q : Request) (m : Mem) (p : Word) (i : Nat) :=
  t.rip = b+p ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp ∧
  ptr t = ptr s ∧ table t = table s ∧ t.regs.rsi = word q.input.length ∧
  t.regs.rcx = word i ∧ t.mem = m ∧ Kept s t

def Carry (t : Cpu) (q : Request) (j : Nat) (x : Peer) :=
  t.regs.r8 = word j ∧ t.regs.r9 = x.setWidth 64 ∧ t.regs.r10 = key (-1) (q.score x)

def AtPhase (b : Word) (s t : Cpu) (q : Request) (m : Mem) : Phase → Prop
  | .outer i => Frame b s t q m 8 i
  | .inner i j x => Frame b s t q m 121 i ∧ Carry t q j x
  | .place i j x => Frame b s t q m 261 i ∧ Carry t q j x

def AtNew (b : Word) (s t : Cpu) (q : Request) (m : Mem) (i : Nat) (x : Peer) :=
  Frame b s t q m 38 i ∧ t.regs.r9 = x.setWidth 64 ∧ t.regs.r10 = q.score x

def AtOld (b : Word) (s t : Cpu) (q : Request) (m : Mem) (i j : Nat) (x : Peer) (v : Word) :=
  Frame b s t q m 156 i ∧ Carry t q (j+1) x ∧ t.regs.r11 = v

def AtCmp (b : Word) (s t : Cpu) (q : Request) (m : Mem) (i j : Nat) (x : Peer) (v : Word) :=
  Frame b s t q m 236 i ∧ Carry t q (j+1) x ∧ t.regs.r11 = v

end Libp2p.SortScore.X86_64
