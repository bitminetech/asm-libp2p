import Proofs.StreamOpenWords
import Proofs.StreamNewWrites

namespace Libp2p.StreamOpen


theorem connAligned {q : Request} (v : Valid q) : (conn q).toNat % 8 = 0 := by
  have := v.table.aligned
  unfold conn StreamNew.conn StreamNew.word
  rw [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
  omega

theorem slotAligned {q : Request} (v : Valid q) (nz : slot q ≠ 0) : (slot q).toNat % 8 = 0 := by
  unfold slot
  rw [(StreamNew.record v.table nz).2]
  have := v.table.table.2.1
  omega

theorem prevAligned {q : Request} (v : Valid q) :
    (StreamNew.previous (create q)).toNat % 8 = 0 := by
  have := v.table.table.2.1
  unfold StreamNew.previous StreamNew.word
  rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),BitVec.toNat_ofNat,
    BitVec.toNat_mul,Nat.add_mod,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),
    Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
  rw [show (368:Word).toNat = 368 from rfl]
  omega

theorem readSlot {M : Type} (store : M → Word → Word → M) (load : M → Word → Word)
    {q : Request} (v : Valid q) (p out : Word) (m : M)
    (same : ∀ t x, load (store t out x) out = x)
    (away : ∀ t x i, i % 8 = 0 → i+8 ≤ q.extent → load (store t (p+word i) x) out = load t out) :
    load (StreamNew.reference store p out (create q) m) out = slot q := by
  have base := StreamNew.reserveOut (p:=p) (q:=create q) store load same m
  rw [StreamNew.reference]
  split
  · exact base
  next nz =>
    have one (t : M) (x y : Word) (k : Nat) (al : y.toNat % 8 = 0) (mul : k % 8 = 0) (h : y.toNat+k+8 ≤ q.extent) :
        load (store t (p+y+word k) x) out = load t out := by
      simpa only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_assoc] using away t x (y.toNat+k) (by omega) h
    have row := (StreamNew.range v.table nz).2
    have owner := (StreamNew.ownerRange v.table).2
    have space := v.table.storage
    change (StreamNew.slot (create q)).toNat + 368 ≤ q.extent at row
    change (create q).streams.offset + _ ≤ q.extent at space
    rw [StreamNew.link]
    split
    · refine (one _ _ (StreamNew.conn (create q)) 1528 (connAligned v) (by decide) (by omega)).trans ?_
      refine (one _ _ (StreamNew.conn (create q)) 1520 (connAligned v) (by decide) (by omega)).trans ?_
      rw [StreamNew.populate]
      refine (one _ _ (StreamNew.slot (create q)) 112 (slotAligned v nz) (by decide) (by omega)).trans ?_
      refine (one _ _ (StreamNew.slot (create q)) 120 (slotAligned v nz) (by decide) (by omega)).trans ?_
      refine (one _ _ (StreamNew.slot (create q)) 96 (slotAligned v nz) (by decide) (by omega)).trans ?_
      refine (one _ _ (StreamNew.slot (create q)) 88 (slotAligned v nz) (by decide) (by omega)).trans ?_
      refine (one _ _ (StreamNew.slot (create q)) 72 (slotAligned v nz) (by decide) (by omega)).trans ?_
      refine (one _ _ (StreamNew.slot (create q)) 64 (slotAligned v nz) (by decide) (by omega)).trans ?_
      refine (one _ _ (StreamNew.slot (create q)) 56 (slotAligned v nz) (by decide) (by omega)).trans ?_
      refine (one _ _ (StreamNew.slot (create q)) 24 (slotAligned v nz) (by decide) (by omega)).trans ?_
      refine (one _ _ (StreamNew.slot (create q)) 16 (slotAligned v nz) (by decide) (by omega)).trans ?_
      refine (one _ _ (StreamNew.slot (create q)) 8 (slotAligned v nz) (by decide) (by omega)).trans ?_
      exact base
    next prev =>
      have fit := (StreamNew.previousRange v.table prev).2
      change (StreamNew.previous (create q)).toNat + 368 ≤ q.extent at fit
      refine (one _ _ (StreamNew.previous (create q)) 120 (prevAligned v) (by decide) (by omega)).trans ?_
      refine (one _ _ (StreamNew.conn (create q)) 1528 (connAligned v) (by decide) (by omega)).trans ?_
      refine (one _ _ (StreamNew.conn (create q)) 1520 (connAligned v) (by decide) (by omega)).trans ?_
      rw [StreamNew.populate]
      refine (one _ _ (StreamNew.slot (create q)) 112 (slotAligned v nz) (by decide) (by omega)).trans ?_
      refine (one _ _ (StreamNew.slot (create q)) 120 (slotAligned v nz) (by decide) (by omega)).trans ?_
      refine (one _ _ (StreamNew.slot (create q)) 96 (slotAligned v nz) (by decide) (by omega)).trans ?_
      refine (one _ _ (StreamNew.slot (create q)) 88 (slotAligned v nz) (by decide) (by omega)).trans ?_
      refine (one _ _ (StreamNew.slot (create q)) 72 (slotAligned v nz) (by decide) (by omega)).trans ?_
      refine (one _ _ (StreamNew.slot (create q)) 64 (slotAligned v nz) (by decide) (by omega)).trans ?_
      refine (one _ _ (StreamNew.slot (create q)) 56 (slotAligned v nz) (by decide) (by omega)).trans ?_
      refine (one _ _ (StreamNew.slot (create q)) 24 (slotAligned v nz) (by decide) (by omega)).trans ?_
      refine (one _ _ (StreamNew.slot (create q)) 16 (slotAligned v nz) (by decide) (by omega)).trans ?_
      refine (one _ _ (StreamNew.slot (create q)) 8 (slotAligned v nz) (by decide) (by omega)).trans ?_
      exact base

end Libp2p.StreamOpen
