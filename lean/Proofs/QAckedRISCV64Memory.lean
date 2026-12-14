import Proofs.QAckedRISCV64Access
import Proofs.MplexHeaderRISCV64Boundary

namespace Libp2p.QAcked.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline
open Discv5.RISCV64.LinuxRAM hiding Placement
open Handle.RISCV64 (Machine)
open QStreamOf.RISCV64 (Observation)
open VarintLength.RISCV64 (patchWord applyPeerWrites applyPeerWrites_regs put_patch_commute
  mappedBytes_peers patchWord_commute_peers address_offset patchWord_mem_congr)
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000

variable [placement : Placement] {c : Call} {p : Mapping} {s t u : Machine}
  {saved : Fin 13 → Address} {i j : Fin 48}

open MplexHeader.RISCV64 (mapped_equal mapped_saved_word)
open ShellPollSet.RISCV64 (patchWord_outside)

def Apart (p : Mapping) (a b : Address) (n : Nat) : Prop :=
  ∀ i < n, ∀ j < 8, p.physical (a + BitVec.ofNat 64 i) ≠ p.physical b + BitVec.ofNat 64 j

theorem separate (e : Entry c p s saved) {r q : Region} {a b : Address} {n : Nat}
    (hr : r ∈ regions c) (hq : q ∈ regions c) (ne : r ≠ q)
    (x : Span r a n) (y : Span q b 8) (w : Writable c b) : Apart p a b n := by
  intro k hk l hl
  rw [← e.contiguous b w l hl]
  obtain ⟨d,hd,eq⟩ := region_member_offset (x k hk)
  obtain ⟨f,hf,other⟩ := region_member_offset (y l hl)
  rw [eq,other]
  exact e.physicalSeparate r hr q hq ne d hd f hf

theorem slots (e : Entry c p s saved) (k l : Fin 16) (ne : k ≠ l) :
    Apart p (c.slot k) (c.slot l) 8 := by
  intro m hm n hn
  rw [← e.contiguous _ (.inl ⟨l,rfl⟩) n hn,Call.slot,Call.slot,address_offset,address_offset]
  have h : k.val ≠ l.val := fun he => ne (Fin.ext he)
  have := k.isLt
  have := l.isLt
  intro eq
  have bad := e.injective (stackRegion c) (by simp [regions]) (k.val*8+m)
    (by change _ < 128;omega) (l.val*8+n) (by change _ < 128;omega) eq
  omega

theorem outsideStack (e : Entry c p s saved) {r : Region} {a : Address} {n : Nat}
    (hr : r ∈ regions c) (ne : r ≠ stackRegion c) (x : Span r a n) (k : Fin 16) :
    Apart p a (c.slot k) n :=
  separate e hr (by simp [regions]) ne x (slot_span e k) (.inl ⟨k,rfl⟩)

omit placement in
theorem patchPreserves {a b : Address} {n : Nat} (apart : Apart p a b n) (m : Machine) (v : Address) :
    mappedBytes (p.view (patchWord m (p.physical b) v)) a n =
      mappedBytes (p.view m) a n := by
  apply mapped_equal
  intro k hk
  change ((patchWord m (p.physical b) v).mem[(p.physical (a + BitVec.ofNat 64 k)).toNat]?).getD 0 =
    (m.mem[(p.physical (a + BitVec.ofNat 64 k)).toNat]?).getD 0
  rw [patchWord_outside _ _ _ _ (apart k hk)]

theorem read_slot (e : Entry c p s saved) (k : Fin 16) (v : Address) (m : Machine) :
    word p (patchWord m (p.physical (c.slot k)) v) (c.slot k) = v :=
  mapped_saved_word _ _ _ _ (e.contiguous _ (.inl ⟨k,rfl⟩))

omit placement in
theorem sameData (mem : t.mem = u.mem) (p : Mapping) (a : Address) (n : Nat) :
    mappedBytes (p.view t) a n = mappedBytes (p.view u) a n := by
  simp only [Discv5.RISCV64.LinuxRAM.Placement.view,mem]

theorem codeApart (e : Entry c p s saved) {a : Address} (w : Writable c a) :
    Apart p c.base a executableExtent := by
  have span : Span (wrapCode c) c.base executableExtent :=
    fun k hk => VarintLength.RISCV64.region_contains_offset _ (e.valid _ (by simp [regions])) k hk
  rcases w with ⟨k,rfl⟩|⟨hit,rfl⟩
  · exact outsideStack e (by simp [regions]) (by intro h; have bad : 112 = 128 := congrArg Region.size h; contradiction) span k
  · have ne : wrapCode c ≠ stateRegion c := by
      have nd := e.regionDistinct
      simp only [regions,List.nodup_cons,List.mem_cons,not_or] at nd
      exact nd.1.2.2.1
    exact separate e (by simp [regions]) (by simp [regions]) ne span (flight_span e hit) (.inr ⟨hit,rfl⟩)

theorem keepImage (e : Entry c p s saved) (img : ImageMapped (p.view t) c.base)
    {a : Address} (w : Writable c a) (v : Address) :
    ImageMapped (p.view (patchWord t (p.physical a) v)) c.base := by
  intro k hk
  rw [← img k hk]
  change ((patchWord t (p.physical a) v).mem[(p.physical (c.base + BitVec.ofNat 64 k)).toNat]?).getD 0 =
    (t.mem[(p.physical (c.base + BitVec.ofNat 64 k)).toNat]?).getD 0
  rw [patchWord_outside _ _ _ _ (codeApart e w k (by rw [image_length] at hk;unfold executableExtent;omega))]

theorem live_store (e : Entry c p s saved) (live : Live c p s t i) {a : Address}
    (grant : Writable c a) (val : Address)
    (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    Live c p s (storeAdvance p c.base i t a val) j :=
  ⟨stable_put (stable_patch (stable_put live.stable .nextPC _ rfl) _ _ (e.ordinary a grant)) .PC _ rfl,
    keepImage e live.image grant val, (read_put _ _ _).trans (congrArg some (pc_next _ i j next))⟩

end Libp2p.QAcked.RISCV64
