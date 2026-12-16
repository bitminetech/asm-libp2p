import Proofs.GSRpcARM64Call
namespace Libp2p.GSRpc.ARM64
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

def Returned (b : Word) (s t : State) (q : Request) :=
  t.pc = b+64 ∧ t.status = .Running ∧ t.sp = frame s ∧ ambient t = ambient {s with sp := frame s} ∧ Kept s t ∧ t.mem = allocated s q

def Ready (s t : State) (pc x : Word) (m : Memory) :=
  t.pc = pc ∧ t.status = .Running ∧ t.sp = frame s ∧ ambient t = ambient {s with sp := frame s} ∧ Kept s t ∧ (arg t) = (arg s) ∧ t.readReg64 .x2 = x ∧ t.mem = m

def Writing (s t : State) (pc x w : Word) (m : Memory) :=
  Ready s t pc x m ∧ t.readReg64 .x3 = (ptr s) ∧ t.readReg64 .x4 = w

theorem recordEq (a : Args b s t q) :
    GSAlloc.ARM64.events (b-1744) t q.heap = middle b s q := by
  unfold middle GSAlloc.ARM64.events
  have same : GSAlloc.ARM64.record (b-1744) t q.heap =
      GSAlloc.ARM64.record (b-1744) s q.heap := by
    funext x
    cases x <;> simp only [GSAlloc.ARM64.record,GSAlloc.ARM64.arg,show GSAlloc.ARM64.ptr t = GSAlloc.ARM64.ptr s from a.state,show GSAlloc.ARM64.out t = GSAlloc.ARM64.out s from a.request]
  rw [same]

theorem invest (e : CallBoundary b s q) (a : Args b s t q) :
    ∃ u, GSAlloc.ARM64.Segment (b-1744) t (middle b s q) u ∧ Returned b s u q := by
  obtain ⟨u,sg,abi,_,mem,_⟩ := GSAlloc.ARM64.verified (boundary e a)
  unfold GSAlloc.ARM64.Run at sg
  rw [recordEq a] at sg
  have resultEq : u.mem = allocated s q := by
    unfold allocated
    rw [←a.memory,←a.state,←a.request]
    exact mem

  exact ⟨u,sg,abi.1.trans a.link,(congrArg State.status abi.2.1).trans a.live,
    (congrArg State.sp abi.2.1).trans a.stack,abi.2.1.trans a.other,
    fun i hi x y z => (abi.2.2 _ hi).trans (a.regs i hi x y z),resultEq⟩

end Libp2p.GSRpc.ARM64
