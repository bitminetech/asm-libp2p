import Proofs.MsTakeARM64Segments
import Proofs.MsTakeReference
import Proofs.PeerEvictARM64Memory
namespace Libp2p.MsTake.ARM64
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



theorem byteStable {P : Word → Prop} (h : Stable P m n) {p : Word} (inside : P p) (v : Byte) :
    Stable P m (put n p v) := by
  exact ⟨fun a => (write8_perm _ _ _ _).trans (h.1 a),
    fun a k ha => PeerEvict.ARM64.writeByteReadable _ _ _ (h.2.1 a k ha),
    fun a k => by simp only [put,Memory.canWrite, write8_allPerm]; exact h.2.2.1 a k,
    fun a ha => (PeerEvict.ARM64.cellByteWrite n p a v (fun eq => ha (eq.symm ▸ inside))).trans
      (h.2.2.2 a ha)⟩

theorem noHeader (m : Memory) (p : Word) (i : Nat) (hi : i ≤ 160) (v : Word)
    {k : Nat} (hk : k ≤ 16) :
    (m.write64 (p+word k) v).read8 (buffer p+word i) = m.read8 (buffer p+word i) := by
  apply Stable.read8 ((Stable.refl (Contains (p+word k) 8) m).word (fun _ x => x))
  rintro ⟨j,eq⟩
  rw [BitVec.add_assoc,← BitVec.ofNat_add] at eq
  exact state_ne (k:=k+j.val) hi (by omega) eq

variable {count : Nat}

def stateBytes (s : State) (q : Request) := Contains (ptr s) (24+q.capacity)

theorem statePart {p : Word} (k : Nat) (fit : k+8 ≤ 24+q.capacity)
    (h : Contains (ptr s+word k) 8 p) : stateBytes s q p :=
  subrange k fit h

theorem copyPart {k : Nat} (s : State) (fit : k < q.capacity) :
    stateBytes s q (buffer (ptr s)+word k) :=
  ⟨⟨24+k,by omega⟩,by simp only [buffer,word,BitVec.ofNat_add,BitVec.add_assoc];rfl⟩

theorem stateStable (s : State) (h : Fits q count) :
    Stable (stateBytes s q) s.mem (data s q count) := by
  induction count with
  | zero => exact Stable.refl _ _
  | succ n ih =>
    have cap := h.2
    have bound : size q n < q.capacity := by unfold size at *;omega
    exact (byteStable (ih (prior h)) (copyPart s bound) (byteAt q.incoming n)).word (p:=ptr s+8) (v:=word (size q (n+1))) (fun _ z => statePart 8 (by omega) z)

theorem intoOwned {mem : Memory} (h : Stable (stateBytes s q) s.mem mem) :
    Stable (owned s q) s.mem mem :=
  ⟨h.1,h.2.1,h.2.2.1,fun a ha => h.2.2.2 a (fun x => ha (.inl x))⟩

theorem reportStable (s : State) (h : Fits q count) (w : Option Nat) :
    Stable (owned s q) s.mem (finish write (data s q count) (ptr s) w) := by
  cases w with
  | none => exact intoOwned (stateStable s h)
  | some k => exact intoOwned ((stateStable s h).word (p:=ptr s+16) (v:=word k) (fun _ z => statePart 16 (by omega) z))

theorem actionPart {p : Word} (k : Nat) (fit : k+8 ≤ 40)
    (x : Contains (actions s+word k) 8 p) : owned s q p :=
  .inr (subrange k fit x)

theorem sourceByte (e : CallBoundary b s q) (h : Fits q count) (more : count < q.incoming.length) :
    (data s q count).read8 (source q (arg s)+word count) = byteAt q.incoming count := by
  have same := intoOwned (stateStable s h)
  refine Eq.trans (same.read8 _ ?_) (e.fields.2.2.2.2.2 count more)
  intro hx
  exact (e.separate _ hx).2.1 ⟨⟨q.offset+count,by omega⟩,
    by simp only [source,word,BitVec.ofNat_add,BitVec.add_assoc]⟩

theorem savedByte (e : CallBoundary b s q) (h : Fits q count) (i : Nat) (hi : i < size q count) :
    (data s q count).read8 (buffer (ptr s)+word i) = byteAt (prefixBytes q count) i :=
  readFill Memory.read8 put write s.mem (ptr s) e.fields.2.2.2.2.1
    PeerEvict.ARM64.readByteWrite
    (fun t j hj x => noHeader t _ j hj x (k:=8) (by decide)) e.valid h i hi

theorem finalByte (e : CallBoundary b s q) (h : Fits q count) (pos : 0 < size q count) (w : Word) :
    (write (data s q count) (ptr s+16) w).read8 (ptr s+23+word (size q count)) =
      byteAt (prefixBytes q count) (size q count-1) := by
  have := smallSize e.valid h
  rw [lastAddress _ pos]
  exact (noHeader _ _ _ (by omega) _ (k:=16) (by decide)).trans (savedByte e h _ (by omega))

end Libp2p.MsTake.ARM64
