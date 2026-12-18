import Proofs.OnPartialSendARM64Lookup
namespace Libp2p.OnPartialSend.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)

theorem stateRead (e : CallBoundary b s q) (v : Stable (scratch s) s.mem m)
    (j : Nat) (hj : j+8 ≤ q.key.extent) :
    Memory.read64 m (ptr s+word j) = Memory.read64 s.mem (ptr s+word j) := by
  apply v.read64
  intro k hk hit
  exact e.stackApart _ hit (subrange j hj ⟨⟨k,hk⟩,rfl⟩)

theorem subscriptionRead (e : CallBoundary b s q) (good : connected q) (hit : found q)
    (v : Stable (scratch s) s.mem m) :
    Memory.read64 m (topicAddr (ptr s) q) = q.membership := by
  have hr := ((connectedIff e.valid).mp good).1
  have ht := topicBound hit
  have room := PeerTopicAt.recordFits e.valid.matrix hr ht
  let j := PeerTopicAt.slotOffset q.matrix q.key.entries.length (index q) (topic q).toNat
  have addr : topicAddr (ptr s) q = ptr s + word j := by
    unfold topicAddr j PeerTopicAt.slotOffset PeerTopicAt.recordSize
    rw [peerWord,Nat.add_comm q.matrix]
    simp only [word,BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    rfl
  refine Eq.trans ?_ (e.fields.membership good hit)
  rw [addr]
  exact stateRead e v j (by unfold j;unfold PeerTopicAt.recordSize at room;omega)

theorem peerRead (s : State) (q : Request) :
    Memory.read64 (located s q) (frame s+40) = peer q := by
  have first : Memory.read64 (cached s q) (frame s+40) = peer q :=
    (readLater (a:=frame s) (m:=indexed s q) 40 56 (by decide) (by decide) (slotOffset q)).trans
      (readWordWrite _ _ _)
  exact (readLater (a:=frame s) (m:=searching s q) 40 48 (by decide) (by decide)
    (topic q)).trans first

end Libp2p.OnPartialSend.ARM64
