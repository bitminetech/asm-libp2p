import Proofs.StreamResetARM64Setup
import Proofs.YamuxEmitFits
import Proofs.YamuxEmitARM64Bridge
import Proofs.YamuxEmitARM64Segments
namespace Libp2p.YamuxEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open StreamReset.ARM64 (widen thenWrite)
open VarintLength.ARM64 (ambient)

variable {b : Word} {s t u : State} {q : Request} {initial : Cursor}
  {m n : Memory} {rs : List Record} {z : Spot} {P : Word → Prop}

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

theorem loaded (e : Boundary b s q initial) (st : Stable (owned s q) s.mem n) : HasImage b n :=
  image_transport e.code (fun j => st.2.2.2 _ (fun hx => (e.separate _ hx).1 ⟨j,rfl⟩))

theorem Agree.read64 {P : Word → Prop} {m t : Memory} {a : Word}
    (hf : Agree P m t) (apart : ∀ i < 8, ¬ P (address a i)) :
    t.read64 a = m.read64 a := by
  simp only [Memory.read64]
  have same (i : Nat) (hi : i < 8) : t.read8 (address a i) = m.read8 (address a i) :=
    by simp only [Memory.read8,hf _ (apart _ hi)]
  simp only [← show address a 0 = a + 0#64 from rfl,
    ← show address a 1 = a + 1#64 from rfl, ← show address a 2 = a + 2#64 from rfl,
    ← show address a 3 = a + 3#64 from rfl, ← show address a 4 = a + 4#64 from rfl,
    ← show address a 5 = a + 5#64 from rfl, ← show address a 6 = a + 6#64 from rfl,
    ← show address a 7 = a + 7#64 from rfl,
    same 0 (by decide), same 1 (by decide), same 2 (by decide), same 3 (by decide),
    same 4 (by decide), same 5 (by decide), same 6 (by decide), same 7 (by decide)]

variable {b : Word} {s : State} {q : Request}

theorem readAside {x : Word} (h : Agree P m n) (safe : ∀ a, Contains x 8 a → ¬P a) :
    n.read64 x = m.read64 x := h.read64 (fun j hj => safe _ ⟨⟨j,hj⟩,rfl⟩)
theorem sameCells (h : Stable P m n) : Agree P m n := h.2.2.2
theorem stored (m : Memory) (a v : Word) : Memory.read64 (Memory.write64 m a v) a = v := readWordWrite _ _ _

theorem readState (e : Boundary b s q initial) (h : Agree (scratch s) m n) (k : Nat) (fit : Fits q k) :
    Memory.read64 n (ptr s+word k) = Memory.read64 m (ptr s+word k) :=
  readAside h fun _ ha g => e.stackApart _ g (.inl (SeenFind.subrange k fit.2 ha))

theorem fields (e : Boundary b s q initial) (path : Prefix q initial rs z) (go : BeforeFinish z.phase)
    (h : Agree (scratch s) (model s q rs z) n) :
    Metadata (Memory.read64 n) (buffers s) q z.cursor := by
  have md := e.view.cursors _ _ path go
  have eq := readState e h
  have head (c : Chunk) (xs : List Chunk) (he : z.cursor.queue = c::xs) :=
    (headFacts (e.valid _ _ path) he).2.2
  have v := e.valid _ _ path
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · have got := (eq _ (backlogField v)).trans (by simpa only [buffers,Addresses.stream,Addresses.connection,BitVec.ofNat_add,BitVec.add_assoc,BitVec.ofNat_toNat,word,model] using md.backlog : _ = z.cursor.backlog)
    simpa only [buffers,Addresses.stream,Addresses.connection,BitVec.ofNat_add,BitVec.add_assoc,BitVec.ofNat_toNat,word] using got
  · have got := (eq _ (streamField v 64 (by decide) (by decide))).trans (by simpa only [buffers,Addresses.stream,Addresses.connection,BitVec.ofNat_add,BitVec.add_assoc,BitVec.ofNat_toNat,word,model] using md.credit : _ = z.cursor.credit)
    simpa only [buffers,Addresses.stream,Addresses.connection,BitVec.ofNat_add,BitVec.add_assoc,BitVec.ofNat_toNat,word] using got
  · have got := (eq _ (streamField v 72 (by decide) (by decide))).trans (by simpa only [buffers,Addresses.stream,Addresses.connection,BitVec.ofNat_add,BitVec.add_assoc,BitVec.ofNat_toNat,word,model] using md.receive : _ = z.cursor.receive)
    simpa only [buffers,Addresses.stream,Addresses.connection,BitVec.ofNat_add,BitVec.add_assoc,BitVec.ofNat_toNat,word] using got
  · have got := (eq _ (streamField v 80 (by decide) (by decide))).trans (by simpa only [buffers,Addresses.stream,Addresses.connection,BitVec.ofNat_add,BitVec.add_assoc,BitVec.ofNat_toNat,word,model] using md.pending : _ = z.cursor.pending)
    simpa only [buffers,Addresses.stream,Addresses.connection,BitVec.ofNat_add,BitVec.add_assoc,BitVec.ofNat_toNat,word] using got
  · have got := (eq _ (streamField v 88 (by decide) (by decide))).trans (by simpa only [buffers,Addresses.stream,BitVec.ofNat_add,BitVec.add_assoc,BitVec.ofNat_toNat,word,model] using md.head : _ = z.cursor.head)
    simpa only [buffers,Addresses.stream,BitVec.ofNat_add,BitVec.add_assoc,BitVec.ofNat_toNat,word] using got
  · intro c xs he
    have got := (eq _ ((head c xs he).1)).trans (by simpa only [buffers,Addresses.stream,BitVec.ofNat_add,BitVec.add_assoc,BitVec.ofNat_toNat,word,model] using md.length c xs he : _ = c.length)
    simpa only [buffers,Addresses.stream,BitVec.ofNat_add,BitVec.add_assoc,BitVec.ofNat_toNat,word] using got
  · intro c xs he
    have got := (eq _ ((head c xs he).2)).trans (by simpa only [buffers,Addresses.stream,BitVec.ofNat_add,BitVec.add_assoc,BitVec.ofNat_toNat,word,model] using md.sent c xs he : _ = c.sent)
    simpa only [buffers,Addresses.stream,BitVec.ofNat_add,BitVec.add_assoc,BitVec.ofNat_toNat,word] using got

theorem stackWord (s : State) {a : Word} (k : Nat) (bound : k+8 ≤ 160)
    (loc : Contains (frame s+word k) 8 a) : localBytes s a := SeenFind.subrange k bound loc

theorem stateWord (s : State) (q : Request) (k : Nat) (fit : Fits q k) :
    ∀ a, Contains (ptr s+word k) 8 a → rest s q a :=
  fun _ h => .inr (.inr (.inl (SeenFind.subrange k fit.2 h)))

theorem restOwned (s : State) (q : Request) : ∀ a, rest s q a → owned s q a := by
  rintro a (h|h|h)
  · exact .inl (.inl (SeenFind.subrange 96 (by decide : 96+64 ≤ 160) h))
  · exact .inl (.inr h)
  · exact .inr h

theorem childRest (s : State) (q : Request) : ∀ a, working s q a → rest s q a := by
  rintro a (h|h|h|h)
  · obtain ⟨j,eq⟩ := h
    exact .inl ⟨⟨j.val,by omega⟩,eq⟩
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inr h)))

theorem stackStore (s : State) (k : Nat) (fit : k+8 ≤ 160) :
    ∀ a, Contains (frame s+word k) 8 a → scratch s a :=
  fun _ h => .inl (stackWord s k fit h)

theorem stackRest (s : State) (q : Request) (k : Nat) (lo : 96 ≤ k) (hi : k+8 ≤ 160) :
    ∀ a, Contains (frame s+word k) 8 a → rest s q a := by
  intro a h
  apply Or.inl
  have eq : frame s + word k = frame s + 96 + word (k-96) := by
    rw [BitVec.add_assoc,show (96 : Word) = word 96 from rfl,← BitVec.ofNat_add,Nat.add_sub_of_le lo]
  rw [eq] at h
  exact SeenFind.subrange (k-96) (by omega) h

end Libp2p.YamuxEmit.ARM64
