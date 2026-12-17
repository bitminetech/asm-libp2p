import Proofs.MsTakeARM64Memory
import Proofs.OnStreamCloseARM64Ready
namespace Libp2p.MsTake.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}



def updated : Stage → Option Nat
  | .report w _ => w
  | _ => none

def Kept (s t : State) :=
  ambient t = ambient s ∧ ∀ i : BitVec 5, 16 ≤ i.toNat → t.readReg64 (.gpr i) = s.readReg64 (.gpr i)

def AtStage (b : Word) (t : State) : Stage → Prop
  | .outer => t.pc = b+28
  | .scan k a => t.pc = b+76 ∧ r64 t .x8 = word k ∧ r64 t .x9 = word (7*k) ∧ r64 t .x10 = a
  | .check k v => t.pc = b+152 ∧ r64 t .x8 = word k ∧ r64 t .x10 = v
  | .report _ o => t.pc = b+220 ∧ r64 t .x13 = o.code

def Frame (s t : State) (q : Request) (j : Nat) :=
  t.status = .Running ∧ ptr t = ptr s ∧ arg t = source q (arg s) ∧ actions t = actions s ∧
    r64 t .x3 = word j ∧ r64 t .x4 = word (size q j) ∧ r64 t .x5 = word q.incoming.length ∧
    r64 t .x6 = word q.capacity ∧ r64 t .x7 = buffer (ptr s)

def Inv (b : Word) (s t : State) (q : Request) (j : Nat) (f : Stage) :=
  Frame s t q j ∧ AtStage b t f ∧ t.mem = finish write (data s q j) (ptr s) (updated f) ∧ Kept s t

def Check (b : Word) (s t : State) (q : Request) (l : Label) (j : Nat) (f : Stage) :=
  let xs := path l.block
  Located b t xs ∧ trace b t xs = blockTrace b s q l ∧
  Inv b s (roll b t xs) q j f

def Begin (b : Word) (s : State) (q : Request) :=
  Located b s startPath ∧ trace b s startPath = startPath.map (event b s q 0 0) ∧
  Inv b s (roll b s startPath) q 0 .outer

theorem keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
    i ≠ j := by intro eq; subst i; omega

end Libp2p.MsTake.ARM64
