import Proofs.OnPartialSendX86_64Lookup
namespace Libp2p.OnPartialSend.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)


theorem stateRead (e : Boundary r b s q) (v : Stable (scratch s) s.mem m)
    (j : Nat) (hj : j+8 ≤ q.key.extent) :
    read m (ptr s+word j) = read s.mem (ptr s+word j) := by
  apply v.read
  intro _ hk hit
  exact e.stackApart _ hit (sub j hj hk)

theorem subscriptionRead (e : Boundary r b s q) (good : connected q) (hit : found q)
    (v : Stable (scratch s) s.mem m) :
    read m (topicAddr (ptr s) q) = q.membership := by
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

theorem peerRead (b : Word) (s : Cpu) (q : Request) :
    read (located b s q) (frame s+24) = peer q := by
  have first : read (cached s q) (frame s+24) = peer q :=
    (readLater (a:=frame s) (m:=indexed s q) 24 40 (by decide) (by decide) (slotOffset q)).trans
      (stored _ _ _)
  have eq : read (searching b s q) (frame s+24) = read (cached s q) (frame s+24) := by
    have st : Stable (Region (link s) 8) (cached s q) (searching b s q) :=
      wrote (self _ _) (fun _ h => h)
    apply st.read
    rintro _ ⟨j,hj,rfl⟩ ⟨k,hk,eq⟩
    unfold link at eq; bv_omega
  exact (readLater (a:=frame s) (m:=searching b s q) 24 32 (by decide) (by decide)
    (topic q)).trans (eq.trans first)

end Libp2p.OnPartialSend.X86_64
