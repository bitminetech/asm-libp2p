import Proofs.PeerARM64Equal
import Proofs.OnOpenStreamARM64Ranges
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

local instance : Peer.ARM64.Placement := peerPlacement

def early (s : State) (x : Word) := scratch s x ∨ nested s x
def lookupWrites (s : State) (x : Word) :=
  Contains (frame s+72) 8 x ∨ nested s x

theorem earlyRead (e : CallBoundary b s q) (st : Stable (early s) s.mem m)
    (i : Nat) (hi : i+8 ≤ q.extent) :
    Memory.read64 m (ptr s+word i) = Memory.read64 s.mem (ptr s+word i) := by
  apply st.read64
  intro j hj
  have h := subrange i hi (base:=ptr s) (n:=8) (p:=ptr s+word i+word j) ⟨⟨j,hj⟩,rfl⟩
  rintro (g|g)
  · exact e.stackApart _ g h
  · exact (e.privateStack _ g).2 h

theorem starting (s : State) : Stable (early s) s.mem (saved s) :=
  (widen (savedAll s) (Q:=early s) (fun _ h => .inl h)).word
    (p:=frame s+40) (v:=6) (fun _ h => .inl (frameWord s 40 (by decide) h))

theorem firstImage (_b : Word) (s : State) : Stable (early s) s.mem (saved s) :=
  starting s

theorem firstSafe (_b : Word) (s : State) (q : Request) :
    Stable (Rest s q) (spilled s) (saved s) :=
  savedSafe s q

theorem lookupResult (e : CallBoundary b s q) :
    Peer.ARM64.result (invoke s (b+40) (arg s+16) (frame s+72) (saved s)) q.peers = peer q := by
  have k := (headerRead e (firstSafe b s q) 16 (by omega)).trans e.fields.handle
  change word (Peer.lookup q.peers (fun x => Memory.read64 (saved s) (ptr s+word x))
    (Memory.read64 (saved s) (arg s+word 16))) = peer q
  rw [k]
  apply peerRead
  intro j hj
  apply Eq.trans _ (e.fields.headers _ hj)
  apply earlyRead e (firstImage b s)
  have g := e.valid.peers.inState
  unfold Peer.stride at g
  omega

theorem lookupRead (e : CallBoundary b s q) :
    Memory.read64 (looked b s q) (frame s+72) = peer q :=
  Eq.trans (readWordWrite _ _ _) (lookupResult e)


theorem lookupChanges (s u : State) (g : Peer.Geometry)
    (hu : u.sp = frame s) (ho : Peer.ARM64.output u = frame s+72) :
    Stable (lookupWrites s) u.mem (Peer.ARM64.finalMemory u g) := by
  have init : Stable (lookupWrites s) u.mem u.mem := Stable.refl _ _
  have inner (j : Peer.ARM64.StackWord) (x : Word) (h : Contains (Peer.ARM64.slot u j) 8 x) :
      lookupWrites s x := by
    right

    obtain ⟨⟨k,hk⟩,eq⟩ := h
    refine ⟨⟨1200+8*j.val+k,by have := j.isLt; omega⟩,?_⟩
    change x = u.sp + 18446744073709551536#64 + word (8*j.val) + word k at eq
    rw [hu] at eq
    simp only [Fin.val_mk, word] at eq ⊢
    bv_omega
  have first (j : Peer.ARM64.StackWord)  {m : Memory} (st : Stable (lookupWrites s) u.mem m) :
      Stable (lookupWrites s) u.mem (Peer.ARM64.spill u m j) :=
    st.word (fun _ h => inner j _ h)
  have h0 := first 0 init
  have h1 := first 1 h0
  have h2 := first 5 h1
  have h3 := first 6 h2
  have h4 := first 2 h3
  have h5 := first 3 h4
  have h6 := first 4 h5
  have spills : Stable (lookupWrites s) u.mem (Peer.ARM64.spent u 7) := by
    simp only [Peer.ARM64.spent,List.take_succ_cons,List.take_zero,List.foldl_cons,List.foldl_nil]
    exact h6
  have leaf : Stable (lookupWrites s) u.mem (Peer.ARM64.leafMemory u g) :=
    spills.word (p:=Peer.ARM64.slot u 7) (v:=Peer.ARM64.rawResult u g) (fun _ h => inner 7 _ h)

  unfold Peer.ARM64.finalMemory
  exact leaf.word (p:=Peer.ARM64.output u) (v:=Peer.ARM64.result u g) (fun _ h => .inl (by rw [ho] at h; exact h))

theorem lookupStable (b : Word) (s : State) (q : Request) :
    Stable (lookupWrites s) (saved s) (looked b s q) :=
  lookupChanges s (invoke s (b+40) (arg s+16) (frame s+72) (saved s)) q.peers rfl rfl

end Libp2p.OnOpenStream.ARM64
