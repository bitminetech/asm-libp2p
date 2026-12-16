import Proofs.StreamMsProtoX86_64Encoded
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


theorem recover (b : Word) (s : Cpu) (v : Valid q) :
    (encoded b s q).readSize .q (frame s+32) = ptr s ∧
    (encoded b s q).readSize .q (frame s+40) = word q.stream := by
  constructor
  · exact (encKept b s v 32 (by decide)).trans ((readCall _ s 32 (by decide) _).trans ((readApart _ (frame s) 32 56 (by decide) (by decide) _).trans ((readApart _ (frame s) 32 48 (by decide) (by decide) _).trans ((readApart _ (frame s) 32 40 (by decide) (by decide) _).trans (readStored _ _ _)))))
  · exact (encKept b s v 40 (by decide)).trans ((readCall _ s 40 (by decide) _).trans ((readApart _ (frame s) 40 56 (by decide) (by decide) _).trans ((readApart _ (frame s) 40 48 (by decide) (by decide) _).trans (readStored _ _ _))))

theorem writeBelow (m : Mem) (p : Word) (j i : Nat) (below : j+8 ≤ i) (bound : i < 256) (v : Word) :
    (m.writeSize .q (p+word j) v).read (p+word i) = m.read (p+word i) := by
  have h := wordStable (a:=p+word j) (v:=v) (self (Bytes (p+word j) 8) m) (fun _ x => x)
  apply h
  rintro ⟨k,hk,eq⟩
  have := congrArg BitVec.toNat eq
  simp [word,StreamQueue.word,BitVec.toNat_add] at this
  omega

theorem hdrStable (b : Word) (s : Cpu) (v : Valid q) :
    Stable (localBytes s) s.mem (header b s q) :=
  stackWord (stackWord (encLocal b s v) (j:=48) (by decide) _) (j:=56) (by decide) _

theorem packedStable (b : Word) (s : Cpu) (v : Valid q) :
    Stable (localBytes s) s.mem (packed b s q) :=
  stackWord (hdrStable b s v) (j:=64) (by decide) _

theorem preparedStable (b : Word) (s : Cpu) (v : Valid q) :
    Stable (localBytes s) s.mem (prepared b s q) := by
  simpa [prepared,word] using localWord (packedStable b s v) (j:=0) (by decide) (b+112)

theorem headerReady (b : Word) (s : Cpu) (v : Valid q) :
    (prepared b s q).readSize .q (frame s+48) = 0 ∧
    (prepared b s q).readSize .q (frame s+56) = word q.frame.length ∧
    (prepared b s q).readSize .q (frame s+64) = word q.stream ∧
    ∀ i (hi : i < q.frame.length), (prepared b s q).read (frame s+72+word i) = q.frame[i] := by
  refine ⟨?_,?_,?_,?_⟩
  · exact (readCall _ s 48 (by decide) _).trans ((readApart _ (frame s) 48 64 (by decide) (by decide) _).trans ((readApart _ (frame s) 48 56 (by decide) (by decide) _).trans (readStored _ _ _)))
  · exact (readCall _ s 56 (by decide) _).trans ((readApart _ (frame s) 56 64 (by decide) (by decide) _).trans (readStored _ _ _))
  · exact (readCall _ s 64 (by decide) _).trans (readStored _ _ _)
  intro i hi
  have bound := (correct v).2.1
  have addr : frame s+72+word i = frame s+word (72 + i) := by
    simp [word,BitVec.ofNat_add,BitVec.add_assoc]
  refine Eq.trans ?_ ((encRead b s v).2 i hi)
  rw [addr]
  unfold prepared packed header

  have fresh (m : Mem) : (m.writeSize .q (slot s) (b+112)).read (frame s+word (72 + i)) =
      m.read (frame s+word (72 + i)) := by
    have h := writeBelow m (slot s) 0 (8 + (72 + i)) (by omega) (by omega) (b+112)
    rw [word,BitVec.ofNat_add,←BitVec.add_assoc,show slot s + BitVec.ofNat 64 8 = frame s from BitVec.sub_add_cancel _ _] at h
    simpa [word] using h
  rw [fresh]
  exact (writeBelow _ (frame s) 64 (72 + i) (by omega) (by omega) _).trans ((writeBelow _ (frame s) 56 (72 + i) (by omega) (by omega) _).trans ((writeBelow _ (frame s) 48 (72 + i) (by omega) (by omega) _).trans (rfl)))

end Libp2p.StreamMsProto.X86_64
