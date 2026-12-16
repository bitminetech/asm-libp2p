import Proofs.PeerEvictARM64Visit
import Proofs.OnStreamWriteARM64Start
namespace Libp2p.OnStreamWrite.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)
attribute [local instance] AppStream.ARM64.fixedPlacement AppStream.ARM64.fixedStream

def resume (b : Word) (q : Request) :=
  if selected q = 0 then b+136 else if inactive q ≠ 0 then b+136
  else if limit q < total q then b+112 else b+92

def afterSelect (b : Word) (s : State) (q : Request) :=
  if selected q = 0 then checked b s q else if inactive q ≠ 0 then checked b s q else marked b s q

def SelectArgs (s t : State) (q : Request) :=
  Active q → ptr t = ptr s ∧ arg t = arg s ∧ t.readReg64 .x4 = count q

theorem markedStable (b : Word) (s : State) (q : Request) :
    Stable (SafeStack s) (saved s) (marked b s q) :=
  (checkedStable b s q).word (fun _ h => .inr (innerWord s 24 (by decide) h))

theorem grantStack (e : CallBoundary b s q) (st : Stable (Rest s q) (saved s) m)
    (i : Nat) (hi : i+8 ≤ 80) :
    m.canRead (frame s+word i) 8 = true ∧ m.canWrite (frame s+word i) 8 = true :=
  ⟨(allChanges st).2.1 _ _ (e.stack i hi).1, ((allChanges st).2.2.1 _ _).trans (e.stack i hi).2⟩

theorem flagWord (e : CallBoundary b s q) (nz : selected q ≠ 0) :
    (checked b s q).read64 (ptr s+word (selected q)+24) = flags q := by
  have h := slotRange e.valid nz
  have eq := stateAt e (scratchWrites (checkedStable b s q)) (selected q+24) (by omega)
  rw [word,BitVec.ofNat_add,← BitVec.add_assoc] at eq
  exact eq

theorem fresh (e : CallBoundary b s q) (k : Active q) :
    (marked b s q).read64 (arg s+24) = count q ∧
    (marked b s q).read64 (ptr s+word (selected q)+104) = pending q ∧
    (marked b s q).read64 (ptr s+720) = limit q := by
  have h := slotRange e.valid k.1
  have st := scratchWrites (markedStable b s q)
  refine ⟨(eventAt e st 24 (by decide)).trans e.fields.2.1,?_,?_⟩
  · refine (st.read64 ?_).trans (e.fields.2.2.2 k)
    intro j hj ha
    apply (e.stackApart _ ha).1
    exact subrange (selected q) (show selected q+368 ≤ q.row.extent from h)
      (subrange 104 (by decide) ⟨⟨j,hj⟩,rfl⟩)
  · refine (st.read64 ?_).trans e.fields.2.2.1
    have := OnStreamClose.header_fits e.valid.row
    exact fun j hj ha => (e.stackApart _ ha).1 (subrange 720 (by omega) ⟨⟨j,hj⟩,rfl⟩)

theorem above (x y : Word) :
    ((VarintLength.ARM64.compareFlags x y).c && !(VarintLength.ARM64.compareFlags x y).z) =
      decide (y < x) := by
  have h := PeerEvict.ARM64.higher x y
  apply h.trans
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, BitVec.lt_def, BitVec.le_def]
  omega

theorem wordNZ (v : Valid q) (h : selected q ≠ 0) : word (selected q) ≠ 0 := by
  have bound := slotRange v h
  have hi := v.row.extentFits
  intro eq
  have g := congrArg BitVec.toNat eq
  rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at g
  exact h g

def Selection (b : Word) (s t : State) (q : Request) :=
  ∃ u, Part b s q (selectPath q) t u ∧ Live s u (resume b q) ∧
    u.mem = afterSelect b s q ∧ SelectArgs s u q

end Libp2p.OnStreamWrite.ARM64
