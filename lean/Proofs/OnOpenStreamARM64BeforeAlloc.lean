import Proofs.OnOpenStreamARM64PeerMemory
namespace Libp2p.OnOpenStream.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)

theorem lookedSafe (b : Word) (s : State) (q : Request) :
    Stable (Rest s q) (spilled s) (looked b s q) := by
  apply thenWrite (savedSafe s q)
  apply widen (lookupStable b s q)
  rintro x (h|h)
  · left
    apply subrange (n:=8) 32 (by decide)
    simpa [word,BitVec.add_assoc] using h

  · exact .inr (.inr (.inr h))

theorem afterSearch (b : Word) (s : State) (q : Request) :
    Stable (early s) s.mem (looked b s q) := by
  apply thenWrite (starting s)
  apply widen (lookupStable b s q)
  rintro x (h|h)
  · exact .inl (frameWord s 72 (by decide) h)

  · exact .inr h

theorem connectedSafe (b : Word) (s : State) (q : Request) :
    Stable (Rest s q) (spilled s) (connected b s q) :=
  packet (lookedSafe b s q) (conn q) 8 (by decide)

theorem initialReason (e : CallBoundary b s q) :
    Memory.read64 (looked b s q) (frame s+40) = 6 := by
  have st := lookupStable b s q
  apply Eq.trans _ (readWordWrite (spilled s) (frame s+40) 6)
  apply st.read64
  intro j hj
  have localAddr := frameWord s 40 (by decide) (a:=frame s+40+word j) ⟨⟨j,hj⟩,rfl⟩
  rintro (⟨⟨k,hk⟩,eq⟩|h)
  · change frame s+40+word j = frame s+72+word k at eq
    unfold word at eq; bv_omega
  · exact (e.privateStack _ h).1 localAddr

theorem beforeAlloc (e : CallBoundary b s q) (nz : peer q ≠ 0) :
    Memory.read64 (looked b s q) (ptr s+peer q+8) = word q.stream.table.owner ∧
    Memory.read64 (looked b s q) (ptr s+1296) = word q.stream.table.connections ∧
    Memory.read64 (connected b s q) (ptr s+conn q) = q.connectionHeader := by
  have st := afterSearch b s q
  have st' : Stable (early s) s.mem (connected b s q) :=
    st.word (p:=frame s+48) (v:=conn q) (fun _ h => .inl (frameWord s 48 (by decide) h))
  have hp := (peerRange e.valid nz).2
  have hc := (connRange e.valid nz).2
  have first := earlyRead e st ((peer q).toNat+8) (by omega)
  have last := earlyRead e st' (conn q).toNat (by omega)
  simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,← BitVec.add_assoc] at first last
  exact ⟨first.trans (e.fields.owner nz),(earlyRead e st 1296 (by omega)).trans (e.fields.connections nz),
    last.trans (e.fields.phase nz)⟩

end Libp2p.OnOpenStream.ARM64
