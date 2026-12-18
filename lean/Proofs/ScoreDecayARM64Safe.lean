import Proofs.ScoreDecayARM64Verified
namespace Libp2p.ScoreDecay.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {v w : Store} {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)

theorem safeAndSize (b : Word) (s : State) (q : Request) (k : Edge) (h : k.ok q) :
    Safe b s q k ∧ (traceAt b (ptr s) (frame s) q k).length ≤ 16 ∧
    (k.work q).length ≤ 1 := by
  cases k with
  | start =>
    have expanded : traceAt b (ptr s) (frame s) q (.start) = (code (.start)).map
        (event b (ptr s) (frame s) q 0 0) := rfl
    unfold Safe
    rw [expanded]
    refine ⟨?_,by simp [code,Edge.work]⟩
    have a3 : ControlRead s q (ptr s+1328) := ⟨_,_,.peers,rfl⟩
    have a5 : ControlRead s q (ptr s+1336) := ⟨_,_,.peerCount,rfl⟩
    have a6 : ControlRead s q (ptr s+1360) := ⟨_,_,.rows,rfl⟩
    simp [code,event,StackWord,a3,a5,a6] <;> (repeat' apply And.intro) <;> (repeat' first | assumption | (left; assumption) | right)
  | exit =>
    have expanded : traceAt b (ptr s) (frame s) q (.exit) = (code (.exit)).map
        (event b (ptr s) (frame s) q 0 0) := rfl
    unfold Safe
    rw [expanded]
    refine ⟨?_,by simp [code,Edge.work]⟩
    simp [code,event,StackWord] <;> (repeat' apply And.intro) <;> (repeat' first | assumption | (left; assumption) | right)
  | unused i =>
    have expanded : traceAt b (ptr s) (frame s) q (.unused i) = (code (.unused i)).map
        (event b (ptr s) (frame s) q i 0) := rfl
    unfold Safe
    rw [expanded]
    refine ⟨?_,by simp [code,Edge.work]⟩
    obtain ⟨hi,_⟩ := h
    have a9 : ControlRead s q (ptr s+word (peer q i)) := ⟨_,_,(.header i hi),rfl⟩
    have a48 : ControlRead s q (ptr s+1352) := ⟨_,_,.topicCount,rfl⟩
    simp [code,event,StackWord,a9,a48] <;> (repeat' apply And.intro) <;> (repeat' first | assumption | (left; assumption) | right)
  | live i =>
    have expanded : traceAt b (ptr s) (frame s) q (.live i) = (code (.live i)).map
        (event b (ptr s) (frame s) q i 0) := rfl
    unfold Safe
    rw [expanded]
    refine ⟨?_,by simp [code,Edge.work]⟩
    obtain ⟨hi,_⟩ := h
    have a9 : ControlRead s q (ptr s+word (peer q i)) := ⟨_,_,(.header i hi),rfl⟩
    have a12 : ControlRead s q (ptr s+1344) := ⟨_,_,.topics,rfl⟩
    have a14 : ControlRead s q (ptr s+1352) := ⟨_,_,.topicCount,rfl⟩
    simp [code,event,StackWord,a9,a12,a14] <;> (repeat' apply And.intro) <;> (repeat' first | assumption | (left; assumption) | right)
  | absent i j =>
    have expanded : traceAt b (ptr s) (frame s) q (.absent i j) = (code (.absent i j)).map
        (event b (ptr s) (frame s) q 0 j) := rfl
    unfold Safe
    rw [expanded]
    refine ⟨?_,by simp [code,Edge.work]⟩
    obtain ⟨_,hj,_⟩ := h
    have a16 : ControlRead s q (ptr s+word (topic q j)) := ⟨_,_,(.used j hj),rfl⟩
    simp [code,event,StackWord,a16] <;> (repeat' apply And.intro) <;> (repeat' first | assumption | (left; assumption) | right)
  | unscored i j =>
    have expanded : traceAt b (ptr s) (frame s) q (.unscored i j) = (code (.unscored i j)).map
        (event b (ptr s) (frame s) q 0 j) := rfl
    unfold Safe
    rw [expanded]
    refine ⟨?_,by simp [code,Edge.work]⟩
    obtain ⟨_,hj,_⟩ := h
    have a16 : ControlRead s q (ptr s+word (topic q j)) := ⟨_,_,(.used j hj),rfl⟩
    have a18 : ControlRead s q (ptr s+word (topic q j)+8) := ⟨_,_,(.flags j hj),by simp [word,BitVec.ofNat_add,BitVec.add_assoc]⟩
    simp [code,event,StackWord,a16,a18] <;> (repeat' apply And.intro) <;> (repeat' first | assumption | (left; assumption) | right)
  | disabled i j =>
    have expanded : traceAt b (ptr s) (frame s) q (.disabled i j) = (code (.disabled i j)).map
        (event b (ptr s) (frame s) q 0 j) := rfl
    unfold Safe
    rw [expanded]
    refine ⟨?_,by simp [code,Edge.work]⟩
    obtain ⟨_,hj,_⟩ := h
    have a16 : ControlRead s q (ptr s+word (topic q j)) := ⟨_,_,(.used j hj),rfl⟩
    have a18 : ControlRead s q (ptr s+word (topic q j)+8) := ⟨_,_,(.flags j hj),by simp [word,BitVec.ofNat_add,BitVec.add_assoc]⟩
    have a21 : ControlRead s q (ptr s+920) := ⟨_,_,.scoring,rfl⟩
    simp [code,event,StackWord,a16,a18,a21] <;> (repeat' apply And.intro) <;> (repeat' first | assumption | (left; assumption) | right)
  | enabled i j =>
    have expanded : traceAt b (ptr s) (frame s) q (.enabled i j) = (code (.enabled i j)).map
        (event b (ptr s) (frame s) q 0 j) := rfl
    unfold Safe
    rw [expanded]
    refine ⟨?_,by simp [code,Edge.work]⟩
    obtain ⟨_,hj,_⟩ := h
    have a16 : ControlRead s q (ptr s+word (topic q j)) := ⟨_,_,(.used j hj),rfl⟩
    have a18 : ControlRead s q (ptr s+word (topic q j)+8) := ⟨_,_,(.flags j hj),by simp [word,BitVec.ofNat_add,BitVec.add_assoc]⟩
    have a21 : ControlRead s q (ptr s+920) := ⟨_,_,.scoring,rfl⟩
    simp [code,event,StackWord,a16,a18,a21] <;> (repeat' apply And.intro) <;> (repeat' first | assumption | (left; assumption) | right)
  | p2 i j =>
    have expanded : traceAt b (ptr s) (frame s) q (.p2 i j) = (code (.p2 i j)).map
        (event b (ptr s) (frame s) q 0 0) := rfl
    unfold Safe
    rw [expanded]
    refine ⟨?_,by simp [code,Edge.work]⟩
    simp [code,event,StackWord] <;> (repeat' apply And.intro) <;> (repeat' first | assumption | (left; assumption) | right)
  | p3 i j =>
    have expanded : traceAt b (ptr s) (frame s) q (.p3 i j) = (code (.p3 i j)).map
        (event b (ptr s) (frame s) q 0 0) := rfl
    unfold Safe
    rw [expanded]
    refine ⟨?_,by simp [code,Edge.work]⟩
    simp [code,event,StackWord] <;> (repeat' apply And.intro) <;> (repeat' first | assumption | (left; assumption) | right)
  | p3b i j =>
    have expanded : traceAt b (ptr s) (frame s) q (.p3b i j) = (code (.p3b i j)).map
        (event b (ptr s) (frame s) q 0 0) := rfl
    unfold Safe
    rw [expanded]
    refine ⟨?_,by simp [code,Edge.work]⟩
    simp [code,event,StackWord] <;> (repeat' apply And.intro) <;> (repeat' first | assumption | (left; assumption) | right)
  | p4 i j =>
    have expanded : traceAt b (ptr s) (frame s) q (.p4 i j) = (code (.p4 i j)).map
        (event b (ptr s) (frame s) q 0 0) := rfl
    unfold Safe
    rw [expanded]
    refine ⟨?_,by simp [code,Edge.work]⟩
    simp [code,event,StackWord] <;> (repeat' apply And.intro) <;> (repeat' first | assumption | (left; assumption) | right)
  | more i j =>
    have expanded : traceAt b (ptr s) (frame s) q (.more i j) = (code (.more i j)).map
        (event b (ptr s) (frame s) q 0 0) := rfl
    unfold Safe
    rw [expanded]
    refine ⟨?_,by simp [code,Edge.work]⟩
    simp [code,event,StackWord] <;> (repeat' apply And.intro) <;> (repeat' first | assumption | (left; assumption) | right)
  | p7 i =>
    have expanded : traceAt b (ptr s) (frame s) q (.p7 i) = (code (.p7 i)).map
        (event b (ptr s) (frame s) q 0 0) := rfl
    unfold Safe
    rw [expanded]
    refine ⟨?_,by simp [code,Edge.work]⟩
    simp [code,event,StackWord] <;> (repeat' apply And.intro) <;> (repeat' first | assumption | (left; assumption) | right)
  | jump i =>
    have expanded : traceAt b (ptr s) (frame s) q (.jump i) = (code (.jump i)).map
        (event b (ptr s) (frame s) q 0 0) := rfl
    unfold Safe
    rw [expanded]
    refine ⟨?_,by simp [code,Edge.work]⟩
    simp [code,event,StackWord] <;> (repeat' apply And.intro) <;> (repeat' first | assumption | (left; assumption) | right)
  | bump i =>
    have expanded : traceAt b (ptr s) (frame s) q (.bump i) = (code (.bump i)).map
        (event b (ptr s) (frame s) q 0 0) := rfl
    unfold Safe
    rw [expanded]
    refine ⟨?_,by simp [code,Edge.work]⟩
    simp [code,event,StackWord] <;> (repeat' apply And.intro) <;> (repeat' first | assumption | (left; assumption) | right)

theorem safe (b : Word) (s : State) (q : Request) (k : Edge) (h : k ∈ route q) :
    Safe b s q k ∧ Bounded b s q k := by
  have ok := (routePlan q).1.guard h
  obtain ⟨checked,len,calls⟩ := safeAndSize b s q k ok
  refine ⟨checked,len,calls,?_⟩
  intro j hj
  refine ⟨slotOf ok hj,?_⟩
  intro w t u g
  obtain ⟨_,_,_,_,_,limit⟩ := Decay.ARM64.equal.termination _ _ g.entry
  exact limit

end Libp2p.ScoreDecay.ARM64
