import Proofs.GSSendPartialARM64Measure
import Proofs.GSSendPartialARM64CopyRun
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

open GSRpc (code emit encoding emit_append)


theorem fieldAllocated (e : CallBoundary b s q) (z : Reserved b s q) (nz : place q ≠ 0)
    {m : Memory} (d : Partial b s q m) {x : Word} (slot : FieldSlot (arg s) x) :
    peek m x = s.mem.read64 x ∧ m.canRead x 8 = true := by
  obtain ⟨i,lo,hi,al,rfl⟩ := slot
  have req (x : Word) (h : AtByte ((arg s)+word i) 8 x) := requestRange (s:=s) hi h
  refine ⟨?_,(d.full e z nz).2.1 _ _ (e.request i al hi).1⟩
  refine (kept d (fun x h w => e.unaliased x (.inr (writable e nz w).1) (req x h))).trans ?_
  refine (kept z.stable ?_).trans (Eq.trans (argsRead e i hi) ?_)
  · intro x hx
    rintro (w|w|w)
    · exact (e.inner x w).2.2 (req _ hx)
    · exact e.unaliased x (.inr w) (req _ hx)
    obtain ⟨⟨j,hj⟩,rfl⟩ := hx
    obtain ⟨⟨k,hk⟩,he⟩ := w
    simp only [BitVec.add_assoc,BitVec.add_right_inj,word,GSRpc.word,GSAlloc.word,← BitVec.ofNat_add] at he
    have eq := congrArg BitVec.toNat he
    simp only [BitVec.toNat_ofNat] at eq
    omega
  refine (freshWord (m:=sized s q) (x:=(arg s)+word i) (y:=(arg s)+24) 10 ?_).trans ?_
  · exact fun _ h => slotApart (p:=(arg s)) (j:=24) hi (by decide) (by omega) h
  refine (freshWord (m:=buffered s q) (x:=(arg s)+word i) (y:=(arg s)+16) (rpc q).length ?_).trans ?_
  · exact fun _ h => slotApart (p:=(arg s)) (j:=16) hi (by decide) (by omega) h
  exact (fieldSpilled e ⟨i,lo,hi,al,rfl⟩).1

theorem contentRead (e : CallBoundary b s q) (z : Reserved b s q) (nz : place q ≠ 0)
    {m : Memory} (d : Partial b s q m) : Content (Memory.read8 m) (eventPtr s) q := by
  intro f hf i hi
  refine Eq.trans ?_ (e.content f hf i hi)
  have bound := e.valid.within f hf
  have atEvent : Contains (eventPtr s) q.extent (eventPtr s+f.offset+word i) := by
    refine ⟨⟨f.offset.toNat + i,by omega⟩,?_⟩
    simp [word,GSRpc.word,GSAlloc.word,BitVec.ofNat_add,BitVec.add_assoc]
  have outside : ¬footprint s q (eventPtr s+f.offset+word i) :=
    fun h => e.eventSeparate _ h atEvent
  unfold Memory.read8
  rw [(d.full e z nz).2.2.2 _ outside]

end Libp2p.GSSendPartial.ARM64
