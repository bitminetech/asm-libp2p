import Proofs.StreamMsProtoARM64Encoded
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


theorem recover (s : State) (v : Valid q) :
    (encoded s q).read64 (frame s+16) = ptr s ∧
    (encoded s q).read64 (frame s+24) = word q.stream := by
  constructor
  · exact (encKept s v 16 (by decide)).trans (((readApart _ (frame s) 16 40 (by decide) (by decide) _).trans ((readApart _ (frame s) 16 32 (by decide) (by decide) _).trans ((readApart _ (frame s) 16 24 (by decide) (by decide) _).trans (readWordWrite _ _ _)))))
  · exact (encKept s v 24 (by decide)).trans (((readApart _ (frame s) 24 40 (by decide) (by decide) _).trans ((readApart _ (frame s) 24 32 (by decide) (by decide) _).trans (readWordWrite _ _ _))))

theorem writeBelow (m : Memory) (p : Word) (j i : Nat) (below : j+8 ≤ i) (bound : i < 256) (v : Word) :
    (m.write64 (p+word j) v).read8 (p+word i) = m.read8 (p+word i) := by
  have h := wordStable (a:=p+word j) (v:=v) (self (Bytes (p+word j) 8) m) (fun _ x => x)
  apply h.read8
  rintro ⟨k,hk,eq⟩
  have := congrArg BitVec.toNat eq
  simp [word,StreamQueue.word,BitVec.toNat_add] at this
  omega

theorem hdrStable (s : State) (v : Valid q) :
    Stable (localBytes s) s.mem (header s q) :=
  localWord (localWord (encLocal s v) (j:=32) (by decide) _) (j:=40) (by decide) _

theorem packedStable (s : State) (v : Valid q) :
    Stable (localBytes s) s.mem (prepared s q) :=
  localWord (hdrStable s v) (j:=48) (by decide) _

theorem headerReady (s : State) (v : Valid q) :
    (prepared s q).read64 (frame s+32) = 0 ∧
    (prepared s q).read64 (frame s+40) = word q.frame.length ∧
    (prepared s q).read64 (frame s+48) = word q.stream ∧
    ∀ i (hi : i < q.frame.length), (prepared s q).read8 (frame s+56+word i) = q.frame[i] := by
  refine ⟨?_,?_,?_,?_⟩
  · exact ((readApart _ (frame s) 32 48 (by decide) (by decide) _).trans ((readApart _ (frame s) 32 40 (by decide) (by decide) _).trans (readWordWrite _ _ _)))
  · exact ((readApart _ (frame s) 40 48 (by decide) (by decide) _).trans (readWordWrite _ _ _))
  · exact (readWordWrite _ _ _)
  intro i hi
  have bound := (correct v).2.1
  have addr : frame s+56+word i = frame s+word (56 + i) := by
    simp [word,BitVec.ofNat_add,BitVec.add_assoc]
  refine Eq.trans ?_ ((encRead s v).2 i hi)
  rw [addr]
  unfold prepared  header
  exact (writeBelow _ (frame s) 48 (56 + i) (by omega) (by omega) _).trans ((writeBelow _ (frame s) 40 (56 + i) (by omega) (by omega) _).trans ((writeBelow _ (frame s) 32 (56 + i) (by omega) (by omega) _).trans (rfl)))

end Libp2p.StreamMsProto.ARM64
