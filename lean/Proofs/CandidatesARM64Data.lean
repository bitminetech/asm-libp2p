import Proofs.KeepOutboundARM64Array
import Proofs.CandidatesAddresses
import Proofs.CandidatesARM64Segments
import Proofs.CandidatesARM64Memory
namespace Libp2p.Candidates.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

variable {xs : List Index} {k : Nat} {x : Index}

structure Data (s : State) (q : Request) (xs : List Index) (m : Memory) : Prop where
  safe : Stable (region s q) s.mem m
  contents : Contents m.read32 (ptr s) xs
  length : xs.length ≤ q.count

theorem Data.full (z : Data s q xs m) : Stable (owned s q) s.mem m :=
  ⟨z.safe.1,z.safe.2.1,z.safe.2.2.1,fun a h => z.safe.2.2.2 a (fun ha => h (.inl ha))⟩

theorem Data.load (e : CallBoundary b s q) (z : Data s q xs m) {p : Word}
    (h : Source (peers s) (column s) (arg s) q p 8) :
    m.read64 p = s.mem.read64 p :=
  z.safe.read64 (e.listApart _ _ h)

theorem Data.transfer (e : CallBoundary b s q) (z : Data s q xs m) :
    Transfer (m.read64) (arg s) q :=
  ⟨(z.load e .count).trans e.transfer.1, (z.load e .stride).trans e.transfer.2.1,
   (z.load e .need).trans e.transfer.2.2.1, (z.load e .refuse).trans e.transfer.2.2.2.1,
   (z.load e .floor).trans e.transfer.2.2.2.2.1, (z.load e .now).trans e.transfer.2.2.2.2.2⟩

theorem Data.inputs (e : CallBoundary b s q) (z : Data s q xs m) :
    Inputs (m.read64) m.read32 (peers s) (column s) q := by
  intro j hj
  obtain ⟨state,flags,stream,score,member,backoff⟩ := e.inputs j hj
  refine ⟨?_,(z.load e (.flags hj)).trans flags,(z.load e (.stream hj)).trans stream,
    (z.load e (.score hj)).trans score,(z.load e (.membership hj)).trans member,
    (z.load e (.backoff hj)).trans backoff⟩
  refine Eq.trans ?_ state
  exact PeerEvict.ARM64.agreeRead32 _ _ _ fun l hl =>
    z.safe.2.2.2 _ (e.listApart _ _ (.state hj) l hl)

theorem listByte (s : State) (hk : k < q.count) (j : Fin 4) :
    region s q (cell (ptr s) k + word j.val) := by
  refine ⟨⟨4*k+j.val,by omega⟩,?_⟩
  simp only [cell,word,BitVec.ofNat_add,BitVec.add_assoc]

open KeepOutbound.ARM64 (write32_outside read32_updated)
open MplexHeader.ARM64.Memory (Agree)

theorem Data.append (e : CallBoundary b s q) (z : Data s q xs m) (len : xs.length = k) (hk : k < q.count) (v : Index) :
    Data s q (xs ++ [v]) (m.write32 (cell (ptr s) k) v) := by
  have outside (a) (ha : ¬region s q a) : (m.write32 (cell (ptr s) k) v).cells a = m.cells a :=
    write32_outside _ _ _ _ (fun j eq => ha (eq.symm ▸ listByte s hk j))
  refine ⟨⟨?_,?_,?_,?_⟩,?_,by simpa [len] using hk⟩
  · intro a
    simp only [Memory.write32,write8_perm,z.safe.1 a]
  · intro a n ha
    unfold Memory.write32
    iterate 4 apply MplexHeader.ARM64.Memory.write8_canRead
    exact z.safe.2.1 a n ha
  · intro a n
    simp only [Memory.write32,Memory.canWrite,write8_allPerm]
    exact z.safe.2.2.1 a n
  · exact fun a ha => (outside a ha).trans (z.safe.2.2.2 a ha)
  intro i w hi
  by_cases lt : i < xs.length
  · rw [List.getElem?_append_left lt] at hi
    have ilt : i < q.count := by omega
    have eq : k ≠ i := by omega
    rw [← z.contents i w hi]
    apply Agree.read32
    rintro a ⟨j,hj,rfl⟩
    exact write32_outside _ _ _ _ (cellApart _ e.valid ilt hk (Ne.symm eq) ⟨j,hj⟩)

  · rw [List.getElem?_append_right (by omega)] at hi
    have eq : i = k := by
      have bound := (List.getElem?_eq_some_iff.mp hi).choose
      simp only [List.length_cons,List.length_nil] at bound
      omega
    subst i
    simp [len] at hi
    rw [read32_updated,hi]

end Libp2p.Candidates.ARM64
