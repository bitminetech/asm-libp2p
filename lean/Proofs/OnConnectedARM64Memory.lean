import Proofs.OnConnectedGeometry
import Proofs.OnStreamCloseARM64Ready
import Proofs.OnConnectedARM64Segments
import Proofs.OnConnectedReference
import Proofs.PeerEvictARM64Memory
namespace Libp2p.OnConnected.ARM64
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

theorem byteStable {m n : Memory} {P : Word → Prop} (h : Stable P m n)
    {a : Word} (ha : P a) (x : Byte) : Stable P m (n.write8 a x) := by
  refine ⟨fun p => (write8_perm _ _ _ _).trans (h.1 p),
    fun _ _ r => PeerEvict.ARM64.writeByteReadable _ _ _ (h.2.1 _ _ r),
    fun p k => by rw [← h.2.2.1]; simp only [Memory.canWrite,write8_allPerm],?_⟩
  exact fun p out => (PeerEvict.ARM64.cellByteWrite n a p x (fun e => out (e.symm ▸ ha))).trans (h.2.2.2 _ out)

theorem bookedStable (s : State) (q : Request) (f : commit q) :
    Stable (owned s q) s.mem (booked s q) := by
  have st0 := (initial s q).word (p:=(record (ptr s) q)) (v:=security q) (fun _ x => ⟨f,.inl x⟩)
  have st1 := (st0).word (p:=(record (ptr s) q)+8) (v:=updated q) (fun _ x => ⟨f,.inr (.inl x)⟩)
  have st2 := (st1).word (p:=(record (ptr s) q)+152) (v:=word (q.used+28)) (fun _ x => ⟨f,.inr (.inr (.inl x))⟩)
  have st3 := (st2).word (p:=(record (ptr s) q)+1624) (v:=word (q.used+28)) (fun _ x => ⟨f,.inr (.inr (.inr (.inl x)))⟩)

  exact st3

theorem inside {x : Word} (v : Valid q) (h : owned s q x) : Contains (ptr s) (extent q) x := by

  obtain ⟨f,ranges⟩ := h
  apply subrange (slotOffset q) (fitsState v f.1.1)
  change SeenFind.AtByte ((ptr s)+word (slotOffset q)) 1680 x
  rw [← loc]
  have small := f.2
  rcases ranges with header | flag | used | raw | byte
  · simpa using subrange (base:=(record (ptr s) q)) 0 (by decide : 0+8 ≤ 1680) (p:=x) (by simpa using header)
  · simpa using subrange (base:=(record (ptr s) q)) 8 (by decide : 8+8 ≤ 1680) (p:=x) (by simpa using flag)
  · simpa using subrange (base:=(record (ptr s) q)) 152 (by decide : 152+8 ≤ 1680) (p:=x) (by simpa using used)
  · simpa using subrange (base:=(record (ptr s) q)) 1624 (by decide : 1624+8 ≤ 1680) (p:=x) (by simpa using raw)
  · unfold fits at small
    have d : dest (record (ptr s) q) q = (record (ptr s) q) + word (160+q.used) := by simp [dest,word,BitVec.ofNat_add,BitVec.add_assoc]
    rw [d] at byte
    exact subrange (160+q.used) (by omega : 160+q.used+28 ≤ 1680) byte

theorem copyRead (e : CallBoundary b s q) {m : Memory} (h : Stable (owned s q) s.mem m)
    (i : Nat) (hi : i < 28) : m.read8 (address (arg s) i) = payload q i := by
  refine Eq.trans (h.read8 _ ?_) (e.fields.2.2.2.2 i hi)
  intro o
  apply e.buffers _ (inside e.valid o)

  exact ⟨⟨i,by omega⟩,rfl⟩

theorem counted (u : Nat) : BitVec.ofNat 64 u + 28 = BitVec.ofNat 64 (u+28) := by
  rw [BitVec.ofNat_add]
  rfl

theorem zOf (a b : Word) : (AddWithCarry64 a (~~~b) true).2.z = (a == b) :=
  OnStreamClose.ARM64.compare_z a b

theorem capacity (v : Valid q) :
    ((AddWithCarry64 (word q.used) (~~~740) true).2.c &&
    !(AddWithCarry64 (word q.used) (~~~740) true).2.z) = decide (¬fits q) := by
  change ((VarintLength.ARM64.compareFlags (word q.used) 740).c &&
    !(VarintLength.ARM64.compareFlags (word q.used) 740).z) = _
  rw [OnStreamClose.ARM64.carry,OnStreamClose.ARM64.compare_z]
  have hv := v.capacity
  apply Bool.eq_iff_iff.mpr
  simp [fits,word,BitVec.lt_def,← BitVec.toNat_inj,Nat.mod_eq_of_lt (show q.used < 2^64 by omega)]
  omega

def Kept (s t : State) := ambient t = ambient s ∧
  ∀ i : BitVec 5, 16 ≤ i.toNat → t.readReg64 (.gpr i) = s.readReg64 (.gpr i)

def Cursor (b : Word) (s t : State) (q : Request) (i : Nat) :=
  t.pc = b+120 ∧ t.status = .Running ∧ Kept s t ∧
  t.readReg64 .x1 = (arg s) ∧ t.readReg64 .x2 = word i ∧
  t.readReg64 .x3 = 28 ∧ t.readReg64 .x5 = dest (record (ptr s) q) q

theorem keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
    i ≠ j := by intro eq; subst i; omega

end Libp2p.OnConnected.ARM64
