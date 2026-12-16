import Proofs.GSSendMsgSpan
import Proofs.GSSendMsgARM64Emit
namespace Libp2p.GSSendMsg.ARM64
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

open GSRpc (code emit encoding emit_append)


def Partial (b : Word) (s : State) (q : Request) (m : Memory) :=
  Stable (Target (ptr s) q) (allocated b s q) m

theorem writable (e : CallBoundary b s q) (nz : place q ≠ 0) {x : Word}
    (h : Target (ptr s) q x) : Writable s q x := by
  obtain ⟨i,hi,rfl⟩ := h
  exact ⟨payloadOwned e.valid nz hi,e.payloadWrite nz i hi⟩

theorem allWritable (e : CallBoundary b s q) (nz : place q ≠ 0) {x : Word} {n : Nat}
    (h : Offsets (ptr s) q x n) : ∀ i < n, Writable s q (x+word i) :=
  fun i hi => writable e nz (h i hi)

theorem Partial.full (e : CallBoundary b s q) (z : Reserved b s q) (nz : place q ≠ 0)
    {m : Memory} (h : Partial b s q m) : Stable (footprint s q) s.mem m :=
  thenWrite z.full (widen h (fun _ t => .inl (.inr (.inl (writable e nz t).1))))

theorem Partial.topic (e : CallBoundary b s q) (z : Reserved b s q) (nz : place q ≠ 0)
    {m : Memory} (h : Partial b s q m) : peek m ((arg s)+48) = q.topic :=
  (kept h (fun x a t => e.unaliased x (.inr (writable e nz t).1)
    (requestRange (j:=48) (by decide) a))).trans (z.topic e)

theorem Partial.data (e : CallBoundary b s q) (z : Reserved b s q) (nz : place q ≠ 0)
    {m : Memory} (h : Partial b s q m) : peek m ((arg s)+64) = q.dataOff :=
  (kept h (fun x a t => e.unaliased x (.inr (writable e nz t).1)
    (requestRange (j:=64) (by decide) a))).trans (z.data e)

theorem Partial.inner (e : CallBoundary b s q) (z : Reserved b s q) (nz : place q ≠ 0)
    {m : Memory} (h : Partial b s q m) : peek m ((arg s)+56) = inner q :=
  (kept h (fun x a t => e.unaliased x (.inr (writable e nz t).1)
    (requestRange (j:=56) (by decide) a))).trans (z.inner e)

theorem Partial.countRead (e : CallBoundary b s q) (nz : place q ≠ 0)
    {m : Memory} (h : Partial b s q m) : peek m (topicSlot (ptr s) q+16) = count q :=
  (kept h (fun _ a => untouchedLen e.valid nz a)).trans (e.afterReserve nz).1

theorem Partial.dataContents (e : CallBoundary b s q) (nz : place q ≠ 0)
    {m : Memory} (h : Partial b s q m) : Content (m.read8) (ptr s) q := by
  intro i hi
  refine Eq.trans ?_ ((e.afterReserve nz).2.2 i hi)
  unfold Memory.read8
  rw [h.2.2.2 _ (untouchedData e.valid nz hi)]


theorem Partial.contents (e : CallBoundary b s q) (nz : place q ≠ 0)
    {m : Memory} (h : Partial b s q m) : Name (m.read8) (ptr s) q := by
  intro i hi
  refine Eq.trans ?_ ((e.afterReserve nz).2.1 i hi)
  unfold Memory.read8
  rw [h.2.2.2 _ (untouchedName e.valid nz hi)]

end Libp2p.GSSendMsg.ARM64
