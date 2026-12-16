import Proofs.StreamMsProtoX86_64Start
namespace Libp2p.StreamMsProto.X86_64
open X86 hiding Region
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {m n : Mem} {r : Rights} {b : Val} {s t u : Cpu} {q : Request}
open StreamQueue (Bytes Clear)
open StreamQueue.X86_64 (self weaken keep wordStable byteStable)


def area (s : Cpu) := Bytes (frame s+64) 144

theorem encodedStable (b : Word) (s : Cpu) (v : Valid q) :
    Stable (area s) (spill b s q) (encoded b s q) := by
  let p := frame s+64
  have add (i : Nat) (hi : i < 144) : area s (p+word i) := ⟨i,hi,rfl⟩
  have loop (i n : Nat) (h : i+n = q.slice.count) (m : Mem)
      (stable : Stable (area s) (spill b s q) m) :
      Stable (area s) (spill b s q)
        (MsProtoPut.fill q.slice Mem.write (MsProtoPut.dest p q.slice) i m n) := by
    induction n generalizing i m with
    | zero =>
      rw [MsProtoPut.fill]
      apply byteStable stable
      exact MsProtoPut.X86_64.newline_inside p v.slice (by omega : i = q.slice.count)
    | succ n ih =>
      rw [MsProtoPut.fill]
      apply ih (i+1) (by omega)
      apply byteStable stable
      exact MsProtoPut.X86_64.output_inside p v.slice (by omega : i < q.slice.count)
  rw [encoded,←MsProtoPut.layout_eq _ _ _ v.slice,MsProtoPut.layout]
  apply loop 0 _ (Nat.zero_add _)
  apply wordStable _ (fun _ h => by
    obtain ⟨i,hi,rfl⟩ := h
    exact add i (by omega))
  split
  · exact byteStable (self _ _) (add 8 (by decide)) _
  · exact byteStable (byteStable (self _ _) (add 8 (by decide)) _) (add 9 (by decide)) _

theorem areaInside (s : Cpu) : ∀ x, area s x → localBytes s x := by
  rintro _ ⟨i,hi,rfl⟩

  exact ⟨72 + i,by omega,by simp [word,StreamQueue.word,slot,BitVec.sub_eq_add_neg,BitVec.ofNat_add,BitVec.add_assoc];bv_omega⟩

theorem encLocal (b : Word) (s : Cpu) (v : Valid q) :
    Stable (localBytes s) s.mem (encoded b s q) := by
  have l := spillStable b s q
  have h := weaken (encodedStable b s v) (areaInside s)

  exact fun x g => (h x g).trans (l x g)

theorem encRead (b : Word) (s : Cpu) (v : Valid q) :
    (encoded b s q).readSize .q (frame s+64) = word q.frame.length ∧
    ∀ i (hi : i < q.frame.length), (encoded b s q).read (frame s+72+word i) = q.frame[i] := by
  have h := readback (buffer (frame s+64)) v.slice (spill b s q)
  refine ⟨h.1,fun i hi => ?_⟩
  have eq : frame s+64+8 = frame s+72 := by rw [BitVec.add_assoc]; rfl
  rw [←eq]
  exact h.2 i hi

theorem encKept (b : Word) (s : Cpu) (v : Valid q) (j : Nat) (hj : j+8 ≤ 64) :
    (encoded b s q).readSize .q (frame s+word j) = (spill b s q).readSize .q (frame s+word j) := by
  apply keep (encodedStable b s v)
  rintro i hi ⟨k,hk,eq⟩
  have h := congrArg BitVec.toNat eq
  simp [word,BitVec.toNat_add] at h
  omega

end Libp2p.StreamMsProto.X86_64
