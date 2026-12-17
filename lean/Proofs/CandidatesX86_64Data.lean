import Proofs.KeepOutboundX86_64Memory
import Proofs.CandidatesAddresses
import Proofs.CandidatesX86_64Segments
import Proofs.CandidatesX86_64Memory
namespace Libp2p.Candidates.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request} {m n : Mem}

variable {xs : List Index} {k : Nat} {x : Index}

structure Data (s : Cpu) (q : Request) (xs : List Index) (m : Mem) : Prop where
  safe : Stable (region s q) s.mem m
  contents : Packed m (ptr s) xs
  length : xs.length ≤ q.count

theorem Data.full (z : Data s q xs m) : Stable (owned s q) s.mem m :=
  fun a h => z.safe a (fun ha => h (.inl ha))

theorem Data.load (e : Boundary r b s q) (z : Data s q xs m) {p : Word}
    (h : Source (peers s) (column s) (arg s) q p 8) :
    m.readSize .q p = s.mem.readSize .q p :=
  z.safe.read (by rintro a ⟨j,hj,rfl⟩; exact e.listApart _ _ h j hj)

theorem Data.transfer (e : Boundary r b s q) (z : Data s q xs m) :
    Transfer (m.readSize .q) (arg s) q :=
  ⟨(z.load e .count).trans e.transfer.1, (z.load e .stride).trans e.transfer.2.1,
   (z.load e .need).trans e.transfer.2.2.1, (z.load e .refuse).trans e.transfer.2.2.2.1,
   (z.load e .floor).trans e.transfer.2.2.2.2.1, (z.load e .now).trans e.transfer.2.2.2.2.2⟩

theorem Data.inputs (e : Boundary r b s q) (z : Data s q xs m) :
    Inputs (m.readSize .q) (fun a => (m.readSize .d a).setWidth 32) (peers s) (column s) q := by
  intro j hj
  obtain ⟨state,flags,stream,score,member,backoff⟩ := e.inputs j hj
  refine ⟨?_,(z.load e (.flags hj)).trans flags,(z.load e (.stream hj)).trans stream,
    (z.load e (.score hj)).trans score,(z.load e (.membership hj)).trans member,
    (z.load e (.backoff hj)).trans backoff⟩
  refine Eq.trans ?_ state
  apply congrArg (BitVec.setWidth 32)
  exact Mem.readN_congr _ _ _ 4 (fun l hl => z.safe _ (e.listApart _ _ (.state hj) l hl))

theorem listByte (s : Cpu) (hk : k < q.count) (j : Fin 4) :
    region s q (cell (ptr s) k + word j.val) := by
  refine ⟨4*k+j.val,by omega,?_⟩
  simp only [cell,word,BitVec.ofNat_add,BitVec.add_assoc]

open VarintLength.X86_64 (writeN_outside may_readN)
open KeepOutbound.X86_64 (readPeer)

theorem Data.append (e : Boundary r b s q) (z : Data s q xs m) (len : xs.length = k) (hk : k < q.count) (v : Index) :
    Data s q (xs ++ [v]) (m.writeSize .d (cell (ptr s) k) (v.setWidth 64)) := by
  have outside (a) (ha : ¬region s q a) : (m.writeSize .d (cell (ptr s) k) (v.setWidth 64)).read a = m.read a :=
    writeN_outside _ _ _ _ 4 (fun j hj eq => ha (eq.symm ▸ listByte s hk ⟨j,hj⟩))
  refine ⟨fun a ha => (outside a ha).trans (z.safe a ha),?_,by simpa [len] using hk⟩
  intro i w hi
  by_cases lt : i < xs.length
  · rw [List.getElem?_append_left lt] at hi
    have ilt : i < q.count := by omega
    have eq : k ≠ i := by omega
    rw [← z.contents i w hi]
    apply may_readN _ 4
    exact fun j hj => writeN_outside _ _ _ _ 4 (fun l hl =>
      cellApart _ e.valid ilt hk (Ne.symm eq) ⟨j,hj⟩ ⟨l,hl⟩)

  · rw [List.getElem?_append_right (by omega)] at hi
    have eq : i = k := by
      have bound := (List.getElem?_eq_some_iff.mp hi).choose
      simp only [List.length_cons,List.length_nil] at bound
      omega
    subst i
    simp [len] at hi
    rw [readPeer,hi]

end Libp2p.Candidates.X86_64
