import Proofs.KeepOutboundX86_64Memory
import Proofs.SortScoreAddresses
import Proofs.SortScoreX86_64Memory
namespace Libp2p.SortScore.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request} {m n : Mem}

variable {xs : List Peer} {k : Nat} {x : Peer}

structure Data (s : Cpu) (q : Request) (xs : List Peer) (m : Mem) : Prop where
  safe : Stable (owned s q) s.mem m
  contents : Packed m (ptr s) xs
  length : xs.length = q.input.length

theorem Data.score (e : Boundary r b s q) (z : Data s q xs m) (hx : x ∈ q.input) :
    read m (field (table s) x) = q.score x := by
  have inSlot := e.valid.indexes x hx
  refine (z.safe.read ?_).trans (e.scores x hx)
  rintro a ⟨j,hj,rfl⟩ ho
  apply (e.apart _ ho).2
  refine ⟨x.toNat * PeerAt.peerStride + 160 + j,by unfold PeerAt.peerStride; omega,?_⟩
  simp only [field,word,BitVec.ofNat_add,BitVec.add_assoc]

theorem listByte (s : Cpu) (hk : k < q.input.length) (j : Fin 4) :
    owned s q (cell (ptr s) k + word j.val) := by
  refine ⟨4*k+j.val,by omega,?_⟩
  simp only [cell,word,BitVec.ofNat_add,BitVec.add_assoc]

open VarintLength.X86_64 (writeN_outside may_readN)
open KeepOutbound.X86_64 (readPeer)

theorem Data.set (e : Boundary r b s q) (z : Data s q xs m) (hk : k < q.input.length) (v : Peer) :
    Data s q (xs.set k v) (m.writeSize .d (cell (ptr s) k) (v.setWidth 64)) := by
  have outside (a) (ha : ¬owned s q a) : (m.writeSize .d (cell (ptr s) k) (v.setWidth 64)).read a = m.read a :=
    writeN_outside _ _ _ _ 4 (fun j hj eq => ha (eq.symm ▸ listByte s hk ⟨j,hj⟩))
  refine ⟨fun a ha => (outside a ha).trans (z.safe a ha),?_,by simp [z.length]⟩
  intro i w hi
  rw [List.getElem?_set] at hi
  by_cases eq : k = i
  · subst i
    have lt : k < xs.length := z.length.symm ▸ hk
    simp [lt] at hi
    rw [readPeer,hi]
  · simp [eq] at hi
    have ilt : i < q.input.length := z.length ▸ (List.getElem?_eq_some_iff.mp hi).choose
    rw [← z.contents i w hi]
    apply may_readN _ 4
    exact fun j hj => writeN_outside _ _ _ _ 4 (fun l hl =>
      cellApart _ e.valid ilt hk (Ne.symm eq) ⟨j,hj⟩ ⟨l,hl⟩)

end Libp2p.SortScore.X86_64
