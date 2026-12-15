import Proofs.OnStreamCloseARM64Steps
import Proofs.IdxDelARM64Memory
namespace Libp2p.IdxDel.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}


def Frame (pc : Word) (s : State) (q : Request) (h j : Word) (t : State) :=
  t.pc = pc ∧ t.status = .Running ∧ ambient t = ambient s ∧
  t.readReg64 .x0 = ptr s ∧ t.readReg64 .x1 = arg s ∧ t.readReg64 .x2 = input s ∧
  t.readReg64 .x3 = word q.slots ∧ t.readReg64 .x4 = word q.target.index ∧
  t.readReg64 .x5 = word q.stride ∧ t.readReg64 .lr = s.readReg64 .lr ∧
  (∀ j : BitVec 5, 16 ≤ j.toNat → t.readReg64 (.gpr j) = s.readReg64 (.gpr j)) ∧
  t.readReg64 .x6 = h ∧ t.readReg64 .x7 = j

def HashStart (s : State) (q : Request) (h j : Word) (x : Entry) (t : State) (b : Word) :=
  Frame (b+20) s q h j t ∧ t.readReg64 .x8 = word x.index

def Mixing (s : State) (q : Request) (h j : Word) (x : Entry)
    (p acc : Word) (n : Nat) (t : State) (b : Word) :=
  Frame (b+56) s q h j t ∧ t.readReg64 .x9 = p ∧
  t.readReg64 .x10 = word n ∧ t.readReg64 .x11 = acc ∧
  t.readReg64 .x12 = Hash.prime ∧ t.readReg64 .x8 = word x.index

def Reducing (s : State) (q : Request) (h j : Word) (x : Entry)
    (acc : Word) (r n : Nat) (t : State) (b : Word) :=
  Frame (if n = 0 then (b+120) else (b+92)) s q h j t ∧
  t.readReg64 .x9 = word r ∧ t.readReg64 .x10 = word n ∧
  t.readReg64 .x11 = acc ∧ t.readReg64 .x8 = word x.index

end Libp2p.IdxDel.ARM64
