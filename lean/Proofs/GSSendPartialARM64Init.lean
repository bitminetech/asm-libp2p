import Proofs.OnStreamCloseARM64Ready
import Proofs.GSSendPartialARM64Memory
namespace Libp2p.GSSendPartial.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open SeenFind (AtByte)
def Kept (s t : State) : Prop :=
  ∀ i : BitVec 5, 16 ≤ i.toNat → i ≠ 29#5 → i ≠ 30#5 → i ≠ 31#5 →
    t.readReg64 (.gpr i) = s.readReg64 (.gpr i)

theorem keepSmall {i : BitVec 5} (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
    i ≠ j := by intro h; subst j; omega




def AtPC (s t : State) (loc : Word) (m : Memory) :=
  t.pc = loc ∧ t.status = .Running ∧ t.sp = frame s ∧ ambient t = ambient {s with sp := frame s} ∧ Kept s t ∧ t.readReg64 .x29 = frame s ∧ t.mem = m

def Start (s t : State) (loc : Word) :=
  AtPC s t loc (spills s) ∧ ptr t = ptr s ∧ arg t = arg s

structure Args (s t : State) (dest resume : Word) (m : Memory) : Prop where
  pc : t.pc = dest
  live : t.status = .Running
  stack : t.sp = frame s
  other : ambient t = ambient {s with sp := frame s}
  regs : Kept s t
  fp : t.readReg64 .x29 = frame s
  memory : t.mem = m
  state : ptr t = ptr s
  request : arg t = arg s
  link : t.readReg64 .lr = resume


end Libp2p.GSSendPartial.ARM64
