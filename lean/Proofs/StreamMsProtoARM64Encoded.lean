import Proofs.StreamMsProtoARM64Start
namespace Libp2p.StreamMsProto.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}
open StreamQueue (Bytes Clear)
open StreamQueue.ARM64 (self weaken keep wordStable byteStable)


def area (s : State) := Bytes (frame s+48) 144

theorem encodedStable (s : State) (v : Valid q) :
    Stable (area s) (spill s q) (encoded s q) := by
  let p := frame s+48
  have add (i : Nat) (hi : i < 144) : area s (p+word i) := ⟨i,hi,rfl⟩
  have loop (i n : Nat) (h : i+n = q.slice.count) (m : Memory)
      (stable : Stable (area s) (spill s q) m) :
      Stable (area s) (spill s q)
        (MsProtoPut.fill q.slice Memory.write8 (MsProtoPut.dest p q.slice) i m n) := by
    induction n generalizing i m with
    | zero =>
      rw [MsProtoPut.fill]
      apply byteStable stable
      obtain ⟨j,e⟩ := MsProtoPut.ARM64.newline_inside p v.slice (by omega : i = q.slice.count)
      exact ⟨j.val,j.isLt,e⟩
    | succ n ih =>
      rw [MsProtoPut.fill]
      apply ih (i+1) (by omega)
      apply byteStable stable
      obtain ⟨j,e⟩ := MsProtoPut.ARM64.output_inside p v.slice (by omega : i < q.slice.count)
      exact ⟨j.val,j.isLt,e⟩
  rw [encoded,←MsProtoPut.layout_eq _ _ _ v.slice,MsProtoPut.layout]
  apply loop 0 _ (Nat.zero_add _)
  apply wordStable _ (fun _ h => by
    obtain ⟨i,hi,rfl⟩ := h
    exact add i (by omega))
  split
  · exact byteStable (self _ _) (add 8 (by decide)) _
  · exact byteStable (byteStable (self _ _) (add 8 (by decide)) _) (add 9 (by decide)) _

theorem areaInside (s : State) : ∀ x, area s x → localBytes s x := by
  rintro _ ⟨i,hi,rfl⟩

  exact ⟨⟨48 + i,by omega⟩,by simp [word,BitVec.ofNat_add,BitVec.add_assoc]⟩

theorem encLocal (s : State) (v : Valid q) :
    Stable (localBytes s) s.mem (encoded s q) := by
  have l := spillStable s q
  have h := weaken (encodedStable s v) (areaInside s)

  exact ⟨fun a => (h.1 a).trans (l.1 a),fun a n r => h.2.1 _ _ (l.2.1 a n r),
    fun a n => (h.2.2.1 a n).trans (l.2.2.1 a n),fun a g => (h.2.2.2 a g).trans (l.2.2.2 a g)⟩

theorem encRead (s : State) (v : Valid q) :
    (encoded s q).read64 (frame s+48) = word q.frame.length ∧
    ∀ i (hi : i < q.frame.length), (encoded s q).read8 (frame s+56+word i) = q.frame[i] := by
  have h := readback (buffer (frame s+48)) v.slice (spill s q)
  refine ⟨h.1,fun i hi => ?_⟩
  have eq : frame s+48+8 = frame s+56 := by rw [BitVec.add_assoc]; rfl
  rw [←eq]
  exact h.2 i hi

theorem encKept (s : State) (v : Valid q) (j : Nat) (hj : j+8 ≤ 48) :
    (encoded s q).read64 (frame s+word j) = (spill s q).read64 (frame s+word j) := by
  apply keep (encodedStable s v)
  rintro i hi ⟨k,hk,eq⟩
  have h := congrArg BitVec.toNat eq
  simp [word,BitVec.toNat_add] at h
  omega

end Libp2p.StreamMsProto.ARM64
