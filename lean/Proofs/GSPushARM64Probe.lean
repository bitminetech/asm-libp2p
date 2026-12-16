import Proofs.OnStreamCloseARM64Ready
import Proofs.GSPushARM64Restore

namespace Libp2p.GSPush.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}


structure Probe (s t : State) (pc : Word) : Prop extends Fixed s t where
  ip : t.pc = pc
  memory : t.mem = spills s
  state : ptr t = ptr s
  request : arg t = arg s

def Selected (s t : State) (q : Request) :=
  t.readReg64 .x4 = stream (ptr s) q ∧ t.readReg64 .x5 = q.queued

theorem keepSmall {i : BitVec 5} (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
    i ≠ j := by intro h; subst j; omega

theorem isOne (x : Word) : (AddWithCarry64 x (~~~1#64) true).2.z = decide (x = 1#64) :=
  HeapFree.ARM64.equalFlag x 1

theorem isLast (x : Word) : (AddWithCarry64 x 1#64 false).2.z = decide (x = -1#64) :=
  HeapFree.ARM64.nilFlag x

theorem over (x y : Word) :
    ((AddWithCarry64 x (~~~y) true).2.c && !(AddWithCarry64 x (~~~y) true).2.z) =
      decide (y < x) := by
  have carry : (AddWithCarry64 x (~~~y) true).2.c = !decide (x < y) :=
    OnStreamClose.ARM64.carry x y
  rw [carry,HeapFree.ARM64.equalFlag]
  apply Bool.eq_iff_iff.mpr
  simp [BitVec.lt_def,←BitVec.toNat_inj]
  omega

theorem offset (q : Request) :
    q.outbound * 368#64 + word q.table = word (slot q) := by
  rw [BitVec.add_comm]
  exact slotAddr q

theorem spillFields (e : CallBoundary b s q) :
    Inputs (spills s).read64 (ptr s) (arg s) q := by
  have h := e.fields
  refine Inputs.mk (And.intro ?_ ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact ((spilled s).read64 (fun i hi g =>
      (e.separate _ (.inl g)).2.2.1 ⟨⟨i,hi⟩,rfl⟩)).trans h.heap.1
  · exact fun x hx => (spillRead e (x:=ptr s+word x.1) ⟨x.1,HeapFree.totalSlots e.valid.heap x hx,rfl⟩).trans (h.heap.2 x hx)
  · exact ((spilled s).read64 (fun i hi g =>
      e.unaliased _ (.inl g) ⟨⟨i,hi⟩,rfl⟩)).trans h.peer
  · have hc := peerCell e.valid (ptr s) 0 (by decide) (by decide)
    rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at hc
    rw [spillRead e hc]
    exact h.tag
  · exact (spillRead e (peerCell e.valid (ptr s) 72 (by decide) (by decide))).trans h.flags
  · exact (spillRead e (peerCell e.valid (ptr s) 80 (by decide) (by decide))).trans h.outbound
  · exact fun v => (spillRead e (headerCell e.valid (ptr s) 1312 (by decide) (by decide))).trans (h.table v)
  · exact fun v => (spillRead e (streamCell e.valid v (ptr s) 104 (by decide) (by decide))).trans (h.queued v)
  · exact fun v => (spillRead e (headerCell e.valid (ptr s) 720 (by decide) (by decide))).trans (h.limit v)
  · exact fun v => (spillRead e (streamCell e.valid v.1 (ptr s) 96 (by decide) (by decide))).trans (h.tail v)
  · exact fun v => (spillRead e (chunkCell e.valid (ptr s))).trans (h.length v)

end Libp2p.GSPush.ARM64
