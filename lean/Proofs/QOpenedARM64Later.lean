import Proofs.StreamNewARM64Equal
import Proofs.QOpenedARM64LookupAgreement
import Proofs.QOpenedARM64Create
namespace Libp2p.QOpened.ARM64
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

def Later (s : State) (x : Word) := Contains (frame s+48) 80 x ∨ nested s x

theorem laterEarly (h : Stable (Later s) (saved s q) m) : Stable (early s) s.mem m := by
  apply thenWrite (earlySaved s q)
  apply widen h
  rintro x (u|u)
  · exact .inl (subrange 48 (by decide) u)
  · exact .inr u

theorem laterWrite (h : Stable (Later s) (saved s q) m) (v : Word) (j : Nat) (hj : j+8 ≤ 80) :
    Stable (Later s) (saved s q) (Memory.write64 m (frame s+word (48+j)) v) := by
  apply Stable.word h
  intro x hx
  left
  rw [show frame s+word (48+j) = frame s+48+word j by simp [word,BitVec.ofNat_add,BitVec.add_assoc]] at hx
  exact subrange j hj hx

theorem lookedLater (b : Word) (s : State) (q : Request) :
    Stable (Later s) (saved s q) (looked b s q) := by
  apply thenWrite (laterWrite (Stable.refl _ _) q.tag 8 (by decide))
  apply widen (lookupStable b s q)
  rintro x (h|h)
  · obtain ⟨⟨j,hj⟩,eq⟩ := h
    exact .inl ⟨⟨j,by omega⟩,eq⟩
  · exact .inr h

theorem resolvedLater (b : Word) (s : State) (q : Request) :
    Stable (Later s) (saved s q) (resolved b s q) :=
  laterWrite (Stable.refl _ _) (inbound q) 24 (by decide)

theorem laterWire (e : CallBoundary b s q) (h : Stable (Later s) (saved s q) m) :
    Memory.read64 m (frame s+40) = q.wire := by
  apply Eq.trans _ (readWordWrite (spilled s) (frame s+40) q.wire)
  apply h.read64
  rintro j hj (⟨⟨k,hk⟩,eq⟩|n)
  · change frame s+40+word j = frame s+48+word k at eq
    unfold word at eq; bv_omega
  · exact (e.privateStack _ n).1 (frameWord s 40 (by decide) ⟨⟨j,hj⟩,rfl⟩)

theorem failedLater (b : Word) (s : State) (ok : decision q = .create) (v : Valid q)
    (failed : allocated q = 0) :
    Stable (Later s) (saved s q) (createStream b s (resolved b s q) q.create) := by
  let u := invoke s (b+252) (ptr s) (frame s+72) (frame s+48) (createMem s (resolved b s q) q.create.wire)
  have first : Stable (Later s) (saved s q) u.mem := by
    exact laterWrite (laterWrite (resolvedLater b s q) q.create.wire 32 (by decide)) 0 40 (by decide)
  have prep := StreamNew.ARM64.setupAll u q.create
  have middle : Stable (Later s) (saved s q) (StreamNew.ARM64.prepared u q.create) := by
    apply thenWrite first
    apply widen prep
    rintro x ⟨⟨j,hj⟩,eq⟩
    refine .inr ⟨⟨1200+j,by omega⟩,?_⟩
    change x = frame s-80+word j at eq
    simp only [Fin.val_mk,word] at eq ⊢
    bv_omega
  unfold createStream StreamNew.ARM64.result
  rw [StreamNew.reference,if_pos (show StreamNew.slot q.create = 0 from failed)]
  apply StreamNew.reserveKeeps Memory.write64 (Stable (Later s) (saved s q)) _ middle _ _ _ (v.create ok)
  · exact fun nz => False.elim (nz failed)
  · exact fun nz => False.elim (nz failed)
  · intro n hn
    exact laterWrite hn (StreamNew.slot q.create) 0 (by decide)

end Libp2p.QOpened.ARM64
