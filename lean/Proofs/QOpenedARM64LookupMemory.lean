import Proofs.StreamARM64Equal
import Proofs.QOpenedARM64Ranges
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

local instance : Stream.ARM64.Placement := streamPlacement

def early (s : State) (x : Word) := scratch s x ∨ nested s x
def lookupWrites (s : State) (x : Word) :=
  Contains (frame s+48) 8 x ∨ nested s x

theorem earlyRead (e : CallBoundary b s q) (st : Stable (early s) s.mem m)
    (i : Nat) (hi : i+8 ≤ q.extent) :
    Memory.read64 m (ptr s+word i) = Memory.read64 s.mem (ptr s+word i) := by
  apply st.read64
  intro j hj
  have h := subrange i hi (base:=ptr s) (n:=8) (p:=ptr s+word i+word j) ⟨⟨j,hj⟩,rfl⟩
  rintro (g|g)
  · exact e.stackApart _ g h
  · exact (e.privateStack _ g).2 h

theorem earlySaved (s : State) (q : Request) : Stable (early s) s.mem (saved s q) :=
  (widen (savedAll s) (Q:=early s) (fun _ h => .inl h)).word
    (p:=frame s+40) (v:=q.wire) (fun _ h => .inl (frameWord s 40 (by decide) h))

theorem starting (s : State) (q : Request) : Stable (early s) s.mem (lookupMem s q) :=
  (earlySaved s q).word (p:=frame s+56) (v:=q.tag) (fun _ h => .inl (frameWord s 56 (by decide) h))

theorem firstImage (_b : Word) (s : State) (q : Request) : Stable (early s) s.mem (lookupMem s q) :=
  starting s q

theorem firstSafe (_b : Word) (s : State) (q : Request) :
    Stable (Rest s q) (spilled s) (lookupMem s q) :=
  packet (savedSafe s q) q.tag 16 (by decide)

theorem lookupResult (e : CallBoundary b s q) :
    Stream.ARM64.result (invoke s (b+64) (ptr s) (frame s+56) (frame s+48) (lookupMem s q)) q.streams = localSlot q := by
  have k : Memory.read64 (lookupMem s q) (frame s+56) = q.tag :=
    readWordWrite _ _ _
  change word (Stream.lookup q.streams (fun x => Memory.read64 (lookupMem s q) (ptr s+word x))
    (Memory.read64 (lookupMem s q) (frame s+56))) = localSlot q
  rw [k]
  apply localSlotRead
  intro j hj
  apply Eq.trans _ (e.fields.headers _ hj)
  apply earlyRead e (firstImage b s q)
  have g := e.valid.streams.inState
  unfold Stream.stride at g
  omega

theorem lookupRead (e : CallBoundary b s q) :
    Memory.read64 (looked b s q) (frame s+48) = localSlot q :=
  Eq.trans (readWordWrite _ _ _) (lookupResult e)


theorem lookupChanges (s u : State) (g : Stream.Geometry)
    (hu : u.sp = frame s) (ho : Stream.ARM64.output u = frame s+48) :
    Stable (lookupWrites s) u.mem (Stream.ARM64.finalMemory u g) := by
  have init : Stable (lookupWrites s) u.mem u.mem := Stable.refl _ _
  have inner (j : Stream.ARM64.StackWord) (x : Word) (h : Contains (Stream.ARM64.slot u j) 8 x) :
      lookupWrites s x := by
    right

    obtain ⟨⟨k,hk⟩,eq⟩ := h
    refine ⟨⟨1232+8*j.val+k,by have := j.isLt; omega⟩,?_⟩
    change x = u.sp + 18446744073709551568#64 + word (8*j.val) + word k at eq
    rw [hu] at eq
    simp only [Fin.val_mk, word] at eq ⊢
    bv_omega
  have first (j : Stream.ARM64.StackWord)  {m : Memory} (st : Stable (lookupWrites s) u.mem m) :
      Stable (lookupWrites s) u.mem (Stream.ARM64.spill u m j) :=
    st.word (fun _ h => inner j _ h)
  have h0 := first 0 init
  have h1 := first 1 h0
  have h2 := first 2 h1
  have h3 := first 3 h2
  have h4 := first 4 h3
  have spills : Stable (lookupWrites s) u.mem (Stream.ARM64.spent u 5) := by
    simp only [Stream.ARM64.spent,List.take_succ_cons,List.take_zero,List.foldl_cons,List.foldl_nil]
    exact h4
  unfold Stream.ARM64.finalMemory
  exact spills.word (p:=Stream.ARM64.output u) (v:=Stream.ARM64.result u g) (fun _ h => .inl (by rw [ho] at h; exact h))

theorem lookupStable (b : Word) (s : State) (q : Request) :
    Stable (lookupWrites s) (lookupMem s q) (looked b s q) :=
  lookupChanges s (invoke s (b+64) (ptr s) (frame s+56) (frame s+48) (lookupMem s q)) q.streams rfl rfl

end Libp2p.QOpened.ARM64
