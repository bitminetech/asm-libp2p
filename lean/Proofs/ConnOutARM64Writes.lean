import Proofs.ConnOutARM64Noise

namespace Libp2p.ConnOut.ARM64
open Arm64
open MsPut.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request}

def delta (s : State) (q : Request) (a : Word) :=
  Contains (frame s+24) 8 a ∨ updates s q a

theorem inside {a : Word} (v : Valid q) (h : updates s q a) : connByte s a := by
  obtain ⟨f,x|⟨_,x⟩|x⟩ := h
  · exact subrange 152 (by decide) x
  · exact subrange 1624 (by decide) x
  · exact destWithin _ v f x

theorem area (s : State) (q : Request) {a : Word} (h : delta s q a) : changed s q a :=
  h.imp (frameWord s 24 (by decide)) id

theorem altered (v : Valid q) (s : State) :
    Stable (delta s q) (stage s q) (booked s q) := by
  have base := Stable.refl (delta s q) (stage s q)
  unfold booked book
  by_cases f : fits q
  · rw [reserved v f]
    dsimp only
    apply Stable.word
    · split
      · exact base.word (fun _ h => .inr ⟨f,.inl h⟩)
      · rename_i clear
        exact (base.word (fun _ h => .inr ⟨f,.inl h⟩)).word
          (fun _ h => .inr ⟨f,.inr (.inl ⟨Bool.eq_false_iff.mpr clear,h⟩)⟩)
    exact fun _ h => .inl h
  rw [rejected v f]
  exact base

theorem finalChanges (v : Valid q) (s : State) :
    Stable (delta s q) (stage s q) (expected s q) := by
  unfold expected reference
  by_cases f : fits q
  · rw [reserved v f,(size v).1]
    let d := dest (s.readReg64 .x0) q
    have loop (m : Memory) (h : Stable (delta s q) (stage s q) m) (i n : Nat) (lim : i+n = q.message.total) :
        Stable (delta s q) (stage s q) (emit Memory.write8 d q i m n) := by
      induction n generalizing i m with
      | zero => exact h
      | succ n ih =>
        rw [emit]
        exact ih _ (byteStable h (.inr ⟨f,.inr (.inr (atAddr _ (by omega)))⟩) _) (i+1) (by omega)
    exact loop _ (altered v s) 0 _ (Nat.zero_add _)
  rw [rejected v f]
  exact Stable.refl _ _

theorem mainStable (v : Valid q) {m : Memory} (h : Stable (delta s q) (stage s q) m) :
    Stable (changed s q) s.mem m := by
  have top := stagedStable v s
  have start : Stable (changed s q) s.mem (stage s q) :=
    chain (Stable.refl _ _) top (fun _ => Or.inl)
  exact chain start h (fun _ => area s q)

theorem ordinary (v : Valid q) {a : Word} (h : changed s q a) :
    stackByte s a ∨ connByte s a := h.imp id (inside v)

theorem unchanged (e : CallBoundary b s q) {m : Memory}
    (h : Stable (delta s q) (stage s q) m) (k : Nat) (fit : k+8 ≤ 176) (away : k+8 ≤ 24 ∨ 32 ≤ k) :
    m.read64 (address (frame s) k) = (stage s q).read64 (address (frame s) k) := by
  apply h.read64
  intro i hi
  change ¬delta s q (address (address (frame s) k) i)
  rw [addr_add]
  rintro (x|x)
  · exact addrApart (k := 24) (n := 8) (by decide) (by omega) (by omega) x
  · exact e.privateStack _ (atAddr _ (by omega)) (inside e.valid x)

theorem fromStage (e : CallBoundary b s q) {m : Memory}
    (h : Stable (delta s q) (stage s q) m) (i : Nat) (hi : i < q.message.total) :
    m.read8 (address (frame s+40) i) = payload q i := by
  have bound := (size e.valid).2
  have shift : address (frame s+40) i = address (frame s+32) (8+i) := by
    simp [address,BitVec.ofNat_add,BitVec.add_assoc]; bv_omega
  rw [h.read8,shift]
  · exact (staged (laws _) e.valid (saved s)).2 i hi
  change ¬delta s q (address (address (frame s) 40) i)
  rw [addr_add]
  rintro (x|x)
  · exact addrApart (k := 24) (n := 8) (by decide) (by omega) (by omega) x
  · exact e.privateStack _ (atAddr _ (by omega)) (inside e.valid x)

theorem offsetWord (v : Valid q) (s : State) (f : fits q) :
    (booked s q).read64 (frame s+24) = BitVec.ofNat 64 q.used := by
  rw [booked,book,reserved v f]
  exact readWordWrite _ _ _

theorem sizeWord (e : CallBoundary b s q) :
    (booked s q).read64 (frame s+32) = BitVec.ofNat 64 q.message.total :=
  (unchanged e (altered e.valid s) 32 (by decide) (by decide)).trans
    (staged (laws _) e.valid (saved s)).1

end Libp2p.ConnOut.ARM64
