import Proofs.CtlExtensionsARM64Memory
import Proofs.OnStreamCloseARM64Ready
namespace Libp2p.CtlExtensions.ARM64
open PbNext (Word word Byte source byteAt Fits Valid Stage Block Label Step Path Response empty invalid scalarResult addByte)
open PbNext (wideZero wideLow nextIndex nextShift nextByte)
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}



def Kept (s t : State) :=
  ambient t = ambient s ∧ ∀ i : BitVec 5, 16 ≤ i.toNat → t.readReg64 (.gpr i) = s.readReg64 (.gpr i)

def AtStage (b : Word) (t : State) (q : Request) (n : Nat) : Stage → Prop
  | .initial => t.pc = b+40 ∧ r64 t .x3 = word n ∧ r64 t .x8 = word q.input.length ∧ r64 t .x9 = 0
  | .scan k j a => t.pc = b+56 ∧ r64 t .x3 = word n ∧ r64 t .x8 = word q.input.length ∧ r64 t .x9 = k ∧ r64 t .x4 = word (7*j) ∧ r64 t .x5 = a
  | .parsed k a => t.pc = b+120 ∧ r64 t .x3 = word n ∧ r64 t .x8 = word q.input.length ∧ r64 t .x9 = k ∧ r64 t .x5 = a
  | .fixed k w j a => t.pc = b+224 ∧ r64 t .x3 = word n ∧ r64 t .x8 = word (8*w) ∧ r64 t .x9 = k ∧ r64 t .x4 = word (8*j) ∧ r64 t .x5 = a
  | .report o => t.pc = b+340 ∧ r64 t .x8 = o.found ∧ r64 t .x9 = o.key ∧ r64 t .x4 = o.value ∧ r64 t .x5 = o.length ∧ r64 t .x3 = o.next

def Frame (s t : State) (q : Request) :=
  t.status = .Running ∧ ptr t = source q (ptr s) ∧ arg t = arg s

def Inv (prev : Word) (b : Word) (s t : State) (q : Request) (j : Nat) (f : Stage) :=
  r64 t .x2 = prev ∧ Frame s t q ∧ AtStage b t q j f ∧ t.mem = s.mem ∧ Kept s t

def Check (prev : Word) (b : Word) (s t : State) (q : Request) (l : Label) (j : Nat) (f : Stage) :=
  let xs := path l.block
  Located b t xs ∧ trace b t xs = blockTrace b s q l ∧
  Inv prev b s (roll b t xs) q j f

def Begin (b : Word) (s : State) (q : Request) :=
  Located b s startPath ∧ trace b s startPath = startPath.map (event b s q 0) ∧
  Inv 0 b s (roll b s startPath) q 0 .initial

theorem keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
    i ≠ j := by intro eq; subst i; omega

end Libp2p.CtlExtensions.ARM64
