import Proofs.OnPartialSendARM64Read
namespace Libp2p.OnPartialSend.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 270000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)


theorem inBuffers {p : Word} (s : State) (f : Bool)
    (h : Contains (arg s+offset f) 152 p) : buffers s p := by
  cases f
  · exact subrange (n:=152) 0 (by decide) (by simpa [offset,word] using h)
  · exact subrange (n:=152) 152 (by decide) (by simpa [offset,word,BitVec.add_assoc] using h)

theorem submitSafe (s : State) (q : Request) : Stable (buffers s) (ready s q) (submitted s q) :=
  ((Stable.refl _ _)).word
    (fun _ h => inBuffers s (decide (includeMessage q)) (subrange 40 (by decide) h))

theorem passedSafe (s : State) (q : Request) : Stable (allBytes s q) s.mem (passed s q) := by
  have both := thenWrite (widen (allChanges (restStack (readySafe s q) q))
    (Q:=allBytes s q) (fun _ h => .inl h))
    (widen (submitSafe s q) (fun _ h => .inr (.inl h)))
  exact both

theorem slotRead (s : State) (q : Request) :
    Memory.read64 (ready s q) (frame s+56) = slotOffset q := by
  have first : Memory.read64 (cached s q) (frame s+56) = slotOffset q :=
    readWordWrite _ _ _
  unfold ready
  split
  · exact first
  have last : Stable (Contains (frame s+48) 8) (searching s q) (located s q) :=
    (Stable.refl _ _).word (fun _ h => h)
  refine Eq.trans ?_ first
  apply last.read64
  rintro j hj ⟨⟨l,hl⟩,eq⟩
  change frame s+56+word j = frame s+48+word l at eq
  unfold word at eq; bv_omega

theorem keptSlot (e : CallBoundary b s q) (j : Nat) (h : j+8 ≤ 80) :
    Memory.read64 (submitted s q) (frame s+word j) = Memory.read64 (ready s q) (frame s+word j) := by
  apply (submitSafe s q).read64
  intro k hk hbuf
  exact (e.outer _ (subrange j h ⟨⟨k,hk⟩,rfl⟩)).2 hbuf

end Libp2p.OnPartialSend.ARM64
