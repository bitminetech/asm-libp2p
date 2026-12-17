import Proofs.ShellPollWindowsARM64Send
import Proofs.PeerEvictARM64Memory
import Models.ShellPollWindowsARM64Contract
namespace Libp2p.ShellPollWindows.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u v : State} {m n : Memory} {rc : BitVec 32}

structure Returned (s v : State) : Prop where
  live : v.status = .Running
  stack : v.sp = frame s
  gprs : ∀ i : BitVec 5, 18 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 29#5 →
    v.regs.regs i = s.regs.regs i
  vectors : ∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat ≤ 15 →
    (v.readVReg128 i).setWidth 64 = (s.readVReg128 i).setWidth 64
  tls : v.tpidrEl0 = s.tpidrEl0
  native : Stable (changed (initial s)) (saved s) v.mem

theorem returned (sent : Sent b s u) (reply : Reply u v (initial s) rc) :
    Returned s v := by
  refine ⟨reply.live,reply.stack.trans sent.stack,?_,?_,reply.keep.2.2.trans sent.kept.2.2,?_⟩
  · intro i lo hi ne
    have n : i ≠ 31#5 := by intro hz;subst i;revert lo hi;decide
    simpa [State.readReg64,RegFile.read,n] using (reply.keep.1 i lo hi).trans (sent.kept.1 i lo hi ne)
  · intro i lo hi
    rw [reply.keep.2.1 i lo hi]; simp [State.readVReg128,sent.kept.2.1]
  · rw [← sent.memory]
    exact ⟨reply.perms,reply.reads,reply.writes,reply.changes⟩

theorem Returned.frameOK (h : Returned s v) : Stable (owned s) s.mem v.mem :=
  thenWrite (widen (saveOK s) (fun _ hp => .inl hp)) (widen h.native (fun _ hp => .inr (.inl hp)))

theorem Returned.slot (h : Returned s v) (e : Boundary b s) (i : Nat) (hi : i+8 ≤ 32) :
    v.mem.read64 (frame s+word i) = (saved s).read64 (frame s+word i) := by
  refine h.native.read64 ?_
  intro j hj hp
  exact e.recordFree _ (inside hp) (subrange i hi ⟨⟨j,hj⟩,rfl⟩)

theorem testBit (v : State) (h : (v.readReg64 .x0).setWidth 32 = rc) :
    (v.readReg64 .x0).getLsbD 31 = rc.getLsbD 31 := by
  rw [← h]
  simp

end Libp2p.ShellPollWindows.ARM64
