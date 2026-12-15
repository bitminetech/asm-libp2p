import Proofs.MuxRstARM64
import Proofs.IdxDelBounds
import Models.IdxDelARM64Schedule
import Proofs.IdxDelARM64Segments
import Proofs.IdxDelReference
import Proofs.PeerEvictARM64Memory
namespace Libp2p.IdxDel.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

theorem image_transport {base : Word} {m n : Memory} (image : HasImage base m)
    (equal : ∀ j : Fin (4 * words.length),
      n.cells (base + BitVec.ofNat 64 j.val) = m.cells (base + BitVec.ofNat 64 j.val)) :
    HasImage base n := by
  intro i
  obtain ⟨alignment, execute, bytes⟩ := image i
  have cell (j : Fin 4) :
      n.cells (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val) =
      m.cells (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val) := by
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using equal ⟨4 * i.val + j.val, by omega⟩
  have h0 := cell 0
  have h1 := cell 1
  have h2 := cell 2
  have h3 := cell 3
  change n.cells (_ + 0#64) = m.cells (_ + 0#64) at h0
  change n.cells (_ + 1#64) = m.cells (_ + 1#64) at h1
  change n.cells (_ + 2#64) = m.cells (_ + 2#64) at h2
  change n.cells (_ + 3#64) = m.cells (_ + 3#64) at h3
  simp only [BitVec.add_zero, BitVec.add_assoc] at h0 h1 h2 h3
  exact ⟨alignment,
    by simpa [Memory.canExec, Memory.allPerm, Memory.perm, Memory.rawPerm, BitVec.add_assoc, h0, h1, h2, h3] using execute,
    by simpa [Memory.read32, Memory.read8, BitVec.add_assoc, h0, h1, h2, h3] using bytes⟩




theorem loaded (e : CallBoundary b s q) (st : Stable (owned s q) s.mem n) : HasImage b n :=
  image_transport e.code (fun j => st.2.2.2 _ (fun hx => (e.separate _ hx).1 ⟨j,rfl⟩))


theorem initial (s : State) (q : Request) : Stable (owned s q) s.mem s.mem :=
  Stable.refl _ _


theorem storeStable (st : Stable (owned s q) s.mem n)
    {i : Nat} (hi : i < q.slots) (v : Cell) :
    Stable (owned s q) s.mem (n.write32 (cell (ptr s) i) v) := by
  refine ⟨fun a => by simp only [Memory.write32,write8_perm,st.1],?_,?_,?_⟩
  · intro a k h
    unfold Memory.write32
    repeat apply PeerEvict.ARM64.writeByteReadable
    exact st.2.1 _ _ h
  · intro a k
    simp only [Memory.canWrite,Memory.write32,write8_allPerm]
    exact st.2.2.1 _ _
  · intro a ha
    refine Eq.trans (MuxRst.ARM64.write32_outside _ _ _ _ ?_) (st.2.2.2 a ha)
    intro j eq
    apply ha
    exact ⟨⟨i*4+j.val,by omega⟩,by simpa only [cell,word,BitVec.ofNat_add,BitVec.add_assoc] using eq⟩

structure Intact (s : State) (q : Request) (i : Nat) (m : Memory) : Prop where
  stable : Stable (owned s q) s.mem m
  unread : ∀ j, i ≤ j → j ≤ q.entries.length →
    Memory.read32 m (cell (ptr s) (pos q j)) = Memory.read32 s.mem (cell (ptr s) (pos q j))

theorem Intact.start (s : State) (q : Request) : Intact s q 0 s.mem :=
  ⟨initial s q,fun _ _ _ => rfl⟩

theorem Intact.skip {i : Nat} (h : Intact s q i n) : Intact s q (i+1) n :=
  ⟨h.stable, fun j hj => h.unread j (by omega)⟩

theorem Intact.store {i hole : Nat} (h : Intact s q i n) (e : CallBoundary b s q)
    (hh : hole < i) (v : Cell) :
    Intact s q i (Memory.write32 n (cell (ptr s) (pos q hole)) v) := by
  refine ⟨storeStable h.stable (pos_lt e.valid _) _,?_⟩
  intro j hj bound
  have bl := e.valid.vacancy
  have ne := positions_distinct e.valid (by omega : hole < j) (by omega)
  refine Eq.trans ?_ (h.unread j hj bound)
  apply PeerEvict.ARM64.agreeRead32
  intro k hk
  exact MuxRst.ARM64.write32_outside _ _ _ _ fun m =>
    cell_sep e.layout (pos_lt e.valid _) (pos_lt e.valid _) (Ne.symm ne) hk m.isLt

theorem rowKept (e : CallBoundary b s q)
    {x : Entry} (hx : x ∈ q.target :: q.entries) (j : Nat) (hj : j < 40) :
    ¬owned s q (row (input s) q x + word j) := by
  intro hit
  have avail := (row_fits e.valid hx).1
  apply (e.separate _ hit).2.2.2
  exact ⟨⟨x.index*q.stride+j,by omega⟩,by rw [row,word,BitVec.ofNat_add,BitVec.add_assoc]⟩

theorem readRow (e : CallBoundary b s q) (st : Stable (owned s q) s.mem n)
    {x : Entry} (hx : x ∈ q.target :: q.entries) :
    n.read64 (row (input s) q x) = s.mem.read64 (row (input s) q x) := by
  exact st.read64 (fun j hj => rowKept e hx j (by omega))

theorem readByte (e : CallBoundary b s q) (st : Stable (owned s q) s.mem n)
    {x : Entry} (hx : x ∈ q.target :: q.entries) (j : Nat) (hj : j < 32) :
    n.read8 (row (input s) q x+8+word j) = s.mem.read8 (row (input s) q x+8+word j) := by
  apply st.read8
  simpa only [word,BitVec.ofNat_add,BitVec.add_assoc] using rowKept e hx (8+j) (by omega)

end Libp2p.IdxDel.ARM64
