import Proofs.GSRpcARM64Segments
import Proofs.GSRpcEdits
import Proofs.GSAllocARM64Equal

namespace Libp2p.GSRpc.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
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




theorem widen {P Q : Word → Prop} (h : Stable P m n) (sub : ∀ a, P a → Q a) : Stable Q m n :=
  ⟨h.1,h.2.1,h.2.2.1,fun a ha => h.2.2.2 a (fun hp => ha (sub a hp))⟩

theorem thenWrite {P : Word → Prop} {o : Memory} (h : Stable P m n) (g : Stable P n o) : Stable P m o :=
  ⟨fun a => (g.1 a).trans (h.1 a),fun a k ha => g.2.1 _ _ (h.2.1 a k ha),
    fun a k => (g.2.2.1 a k).trans (h.2.2.1 a k),
    fun a ha => (g.2.2.2 a ha).trans (h.2.2.2 a ha)⟩

theorem frameWord {a : Word} (s : State) (i : Nat) (h : i+8 ≤ 32)
    (ha : Contains (frame s+word i) 8 a) : localBytes s a := subrange i h ha

theorem stateWord {a : Word} {i : Nat} (h : GSAlloc.Slot q.heap i)
    (ha : Contains (ptr s+word i) 8 a) : stateBytes s q a := subrange i h.2 ha

theorem loaded (e : CallBoundary b s q) (h : Stable (owned s q) s.mem n) : HasImage b n :=
  image_transport e.code fun j => h.2.2.2 _ fun a => (e.separate _ a).1 ⟨j,rfl⟩

theorem alignment (e : CallBoundary b s q) : (frame s).toNat % 16 = 0 ∧
    (frame s+16).toNat % 8 = 0 ∧ (frame s+16).toNat + 8 ≤ 2^64 := by
  have := e.stackAlignment
  have := e.stackExtent
  unfold frame
  bv_omega

theorem byteStable {m n : Memory} {P : Word → Prop} (h : Stable P m n)
    {a : Word} (ha : P a) (x : Byte) : Stable P m (n.write8 a x) := by
  refine ⟨fun p => (write8_perm _ _ _ _).trans (h.1 p),
    fun _ _ r => PeerEvict.ARM64.writeByteReadable _ _ _ (h.2.1 _ _ r),
    fun p k => by rw [← h.2.2.1]; simp only [Memory.canWrite,write8_allPerm],?_⟩
  exact fun p out => (PeerEvict.ARM64.cellByteWrite n a p x (fun e => out (e.symm ▸ ha))).trans (h.2.2.2 _ out)



open SeenFind (AtByte)

abbrev peek := Memory.read64
abbrev poke := Memory.write64
theorem unchanged (m : Memory) (P : Word → Prop) : Stable P m m :=
  Stable.refl _ _

theorem kept {P : Word → Prop} {m n : Memory} (h : Stable P m n) {x : Word}
    (g : ∀ a, AtByte x 8 a → ¬P a) : peek n x = peek m x :=
  h.read64 (fun i hi => g _ ⟨⟨i,hi⟩,rfl⟩)

theorem changed {P : Word → Prop} {m n : Memory} (h : Stable P m n) (x v : Word)
    (g : ∀ a, AtByte x 8 a → P a) : Stable P m (poke n x v) :=
  h.word g

theorem freshWord {m : Memory} {x y : Word} (v : Word)
    (sep : ∀ a, AtByte x 8 a → ¬AtByte y 8 a) :
    peek (poke m y v) x = peek m x :=
  kept (changed (unchanged m (AtByte y 8)) y v (fun _ h => h)) sep

theorem stackRange {x : Word} {j : Nat} (ok : j+8 ≤ 32)
    (h : AtByte (frame s+word j) 8 x) : localBytes s x :=
  (subrange j ok h)
theorem requestRange {x : Word} {j : Nat} (ok : j+8 ≤ 40)
    (h : AtByte ((arg s)+word j) 8 x) : requestBytes s x :=
  (subrange j ok h)
theorem heapRange {x : Word} {j : Nat} (ok : GSAlloc.Slot q.heap j)
    (h : AtByte ((ptr s)+word j) 8 x) : stateBytes s q x :=
  (subrange j ok.2 h)

theorem baseRange {x : Word} (h : AtByte (arg s) 8 x) : requestBytes s x :=
  requestRange (j:=0) (by decide) (by simpa [word,GSAlloc.word] using h)
theorem stackBase {x : Word} (h : AtByte (frame s) 8 x) : localBytes s x :=
  stackRange (j:=0) (by decide) (by simpa [word,GSAlloc.word] using h)

theorem spilled (s : State) : Stable (localBytes s) s.mem (spills s) := by

  unfold spills
  apply changed
  · apply changed
    · apply changed
      · exact changed (unchanged _ _) _ _ (fun _ h => stackBase h)
      exact fun _ h => stackRange (j:=8) (by decide) h
    exact fun _ h => stackRange (j:=16) (by decide) h
  exact fun _ h => stackRange (j:=24) (by decide) h

def setupArea (s : State) (x : Word) := localBytes s x ∨ requestBytes s x

theorem preparedOk (s : State) (q : Request) : Stable (setupArea s) s.mem (saved s q) := by
  have h := widen (spilled s) (Q:=setupArea s) (fun _ z => .inl z)
  have h1 := changed h ((arg s)+32) (body q) (fun _ z => .inr (requestRange (j:=32) (by decide) z))
  have h2 := changed h1 ((arg s)+8) (word (total q)) (fun _ z => .inr (requestRange (j:=8) (by decide) z))
  exact h2

theorem prior (e : CallBoundary b s q) {x : Word} (h : ∀ a, AtByte x 8 a → requestBytes s a) :
    peek (spills s) x = peek s.mem x :=
  kept (spilled s) (fun a ha hs => e.unaliased a (.inl hs) (h a ha))

theorem heapInput (e : CallBoundary b s q) : GSAlloc.Inputs (peek (saved s q)) (ptr s) ((arg s)+8) q.heap := by
  apply heapInputs e.valid e.fields
  · exact readWordWrite _ _ _
  intro j sj
  refine kept (preparedOk s q) ?_
  intro a ha
  have st := heapRange sj ha
  exact fun z => z.elim (e.disjoint a st) (e.unaliased a (.inr st))

theorem allocatedOk (e : CallBoundary b s q) :
    Stable (owned s q) s.mem (allocated s q) := by
  have pre := widen (preparedOk s q) (Q:=owned s q)
    (fun _ h => h.elim Or.inl (fun z => .inr (.inr z)))
  apply afterAlloc e.valid Memory.write64 (ptr s) (arg s) (saved s q) (Stable (owned s q) s.mem)
  · exact changed pre _ _ (fun _ z => .inr (.inr (baseRange z)))
  exact fun _ _ sj _ h => changed h _ _ (fun _ z => .inr (.inl (heapRange sj z)))

theorem receipt (e : CallBoundary b s q) : peek (allocated s q) (arg s) = chunk q := by
  apply afterAlloc e.valid Memory.write64 (ptr s) (arg s) (saved s q) (fun m => peek m (arg s) = chunk q)
  · exact readWordWrite _ _ _
  intro t j sj x h
  exact (freshWord x (fun a ha hs => e.unaliased a (.inr (heapRange sj hs)) (baseRange ha))).trans h

theorem unchangedByAlloc (e : CallBoundary b s q) {x : Word}
    (apart : ∀ a, AtByte x 8 a → ¬AtByte (arg s) 8 a ∧ ¬stateBytes s q a) :
    peek (allocated s q) x = peek (saved s q) x := by
  apply afterAlloc e.valid Memory.write64 (ptr s) (arg s) (saved s q) (fun m => peek m x = peek (saved s q) x)
  · exact freshWord _ (fun a h => (apart a h).1)
  intro t j sj v h
  exact (freshWord v (fun a ha hs => (apart a ha).2 (heapRange sj hs))).trans h

theorem payloadOwned (v : Valid q) (nz : chunk q ≠ 0) {i : Nat} (hi : i < (header q).length) :
    stateBytes s q (origin s q+word i) := by
  have h := span v nz
  refine (⟨⟨(chunk q).toNat + 24 + i,by omega⟩,?_⟩)
  simp [origin,start,word,GSAlloc.word,BitVec.ofNat_add,BitVec.add_assoc]

theorem emitStable {P : Word → Prop} {x : Word} (xs : List Byte) (h : Stable P m n)
    (fits : ∀ i < xs.length, P (x+word i)) : Stable P m (emit Memory.write8 x n xs) := by
  induction xs generalizing n x with
  | nil => exact h
  | cons z zs ih =>
    apply ih (byteStable h (by simpa [word,GSAlloc.word] using fits 0 (by simp)) z)
    intro i hi
    simpa [word,GSAlloc.word,BitVec.ofNat_add,BitVec.add_assoc] using fits (1 + i) (by simp; omega)

end Libp2p.GSRpc.ARM64
