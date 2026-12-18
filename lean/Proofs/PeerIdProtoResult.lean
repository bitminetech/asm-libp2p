import Proofs.PeerIdProtoLocals

namespace Libp2p.PeerIdProto

open Arm64
open Crypto.ARM64.Imported (caller_region_contains_offset)

theorem inlineCopy (m t : Memory) (p dst : Word) (j : Nat) (hj : j < 48) :
    (fill (lane m p) dst t 7).read8 (dst + word (8+j)) = m.read8 (p + word (24+j)) := by
  let k := j / 8
  let b : Fin 8 := ⟨j % 8,by omega⟩
  have w := filled (lane m p) dst t (k+1) 7 (by unfold k; omega) (by decide)
  rw [lane, if_neg (by omega)] at w
  have h := congrArg (fun v : Word => v.extractLsb' (8 * b.val) 8) w
  simp only [readByte, BitVec.add_assoc, ← BitVec.ofNat_add] at h
  have eq : 8 * k + b.val = j := Nat.div_add_mod j 8
  rw [show 8*(k+1)+b.val = 8+j by omega, show 16+8*(k+1)+b.val = 24+j by omega] at h
  exact h

theorem inlineTag (w : Word) :
    (w <<< 56).extractLsb' 48 8 = 0 ∧
    (w <<< 56).extractLsb' 56 8 = (UInt8.ofNat w.toNat).toBitVec := by
  constructor
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [BitVec.getLsbD_extractLsb',BitVec.getLsbD_shiftLeft,show ¬56 ≤ 48+i by omega]
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    change _ = (w.setWidth 8).getLsbD i
    simp [hi,show 56+i < 64 by omega, show ¬56+i < 56 by omega]
    rfl

theorem inlineResult {q : Layout} {m : Memory} (t : Memory)
    (ok : lengthAt m q.transcript ≤ 42) :
    Agreement q m (fill (lane m q.transcript) q.dst t 7).read8 := by
  have sz : (data m q.transcript).size = lengthAt m q.transcript := data_length _ _ _
  have ref := (conformance (data m q.transcript) (by omega)).1
  rw [if_pos (by omega), sz] at ref
  unfold Agreement OutputMatches
  rw [ref]
  intro i hi
  have hdr := filled (lane m q.transcript) q.dst t 0 7 (by decide) (by decide)
  simp [lane,word] at hdr
  have byte (j : Fin 8) := (readByte (fill (lane m q.transcript) q.dst t 7) q.dst j).symm.trans
    (congrArg (fun v : Word => v.extractLsb' (8*j.val) 8) hdr)
  match i with
  | 0 => exact (byte ⟨6,by decide⟩).trans (inlineTag _).1
  | 1 => exact (byte ⟨7,by decide⟩).trans (inlineTag _).2
  | j+2 =>
    have bound : j < lengthAt m q.transcript := by
      simp only [List.length_append, List.length_cons,List.length_nil,Array.length_toList] at hi
      change j+2 < 2 + (data m q.transcript).size at hi
      omega
    rw [show 6+(j+2) = 8+j by omega,inlineCopy _ _ _ _ _ (by omega)]
    simp [data,dataAt]

theorem hashResult {q : Layout} {m t : Memory} {out : Crypto.Baseline.Memory}
    (g : q.Valid) (hdr : Header m q.transcript) (large : 42 < lengthAt m q.transcript)
    (tagged : t.read64 q.dst = tag)
    (frame : Crypto.Baseline.PreservedOutside t.read8 out q.state q.child)
    (digestOk : DigestMatches out q.key (data m q.transcript)) : Agreement q m out := by
  have sz : (data m q.transcript).size = lengthAt m q.transcript := data_length _ _ _
  have ref := (conformance (data m q.transcript) (by rw [sz]; exact hdr.bound)).1
  rw [if_neg (by omega)] at ref
  have tagByte (j : Fin 8) : out (q.dst + word j.val) = tag.extractLsb' (8*j.val) 8 := by
    have addr := caller_region_contains_offset _ g.dst j.val (by change _ < 56; omega)
    have diff : ¬q.state.Contains (q.dst + word j.val) := by
      intro h
      have lo : q.key.toNat ≤ (q.dst + word j.val).toNat := h.1
      have := g.start
      rw [BitVec.toNat_add,BitVec.toNat_ofNat] at lo
      omega
    rw [frame _ diff (fun h => g.stackDst _ ⟨g.inChild _ h,addr⟩),← readByte, tagged]
  unfold Agreement OutputMatches
  rw [ref]
  intro i hi
  match i with
  | 0 => exact tagByte ⟨6,by decide⟩
  | 1 => exact tagByte ⟨7,by decide⟩
  | j+2 =>
    have bound : j < 32 := by simp at hi; omega
    unfold word
    rw [show 6+(j+2) = 8+j by omega, BitVec.ofNat_add, ← BitVec.add_assoc]
    simpa [Layout.key,word] using digestOk ⟨j,bound⟩

end Libp2p.PeerIdProto
