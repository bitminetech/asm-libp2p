import Proofs.PeerEvictRISCV64Found

noncomputable section
namespace Libp2p.PeerEvict.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


theorem Stable.nested (h : Stable p s t) (v : PeerRelease.RISCV64.Stable p t u) :
    Stable p s u := by
  apply h.trans
  refine ⟨fun r hr => v.registers r ?_,v.tags,v.effects,v.cycles,v.choices,v.memory⟩
  cases r <;> first | rfl | contradiction


theorem nested {k : Nat} (e : Boundary c p s) (hit : selected c.q = some k) (h : Staged c p s t k) :
    PeerRelease.RISCV64.Boundary p t (leaf c.base) c.shape (topicRow c.rows c.q k)
      (peer c.peers k) (c.base+112) c.q.row := by
  have lt := selected_bound hit
  have code := keepLeaf e ((spillsAway e e.frameLeaf).trans (outAway e (result c.q) e.outputLeaf))
  have img : PeerRelease.RISCV64.ImageMapped (p.view t) (leaf c.base) := by
    simpa only [Placement.view,h.mem,marked] using code
  have aligned : c.frameBase.toNat % 16 = 0 := by
    have := e.stackAligned
    have := e.space
    simp [Call.frameBase,BitVec.toNat_sub]
    omega
  have even : (leaf c.base).toNat % 2 = 0 := by
    have := e.even
    simp [leaf,BitVec.toNat_add]
    omega
  have header : (⟨c.shape,8⟩ : Region).Valid := by
    have hv := e.argValid
    simp [Call.arg,Region.Valid] at hv ⊢
    omega
  refine ⟨e.valid.1,header,e.recordValid k lt,e.recordAligned k lt,h.slot,e.shapeAligned,
    e.leafValid,e.rowValid k lt,img,h.pc,h.shape,h.row,h.ra,⟨_,h.sp,aligned⟩,even,
    IdxFind.RISCV64.evenOffset c.base 112 e.even (by decide),?_,e.rowAligned k lt,readShape e h.mem,
    fun v hv => e.profile v (h.stable.nested hv),
    fun v hv a n w span => e.fetch v (h.stable.nested hv) a n w (.inr span),
    ?_,?_,fun v hv => e.dataProfile v (h.stable.nested hv),
    fun v hv => e.stateWrite k lt v (h.stable.nested hv),
    e.stateContiguous k lt,?_,fun i hi v hv => e.wordWrite k lt i hi v (h.stable.nested hv),
    ?_,e.wordContiguous k lt,e.slotOrdinary k lt,?_,?_,?_,e.slotSeparate k lt k lt,
    e.slotDistinct k lt k lt⟩
  · intro site member bad
    have lim : site.offset + 4 ≤ 28 := (PeerRelease.RISCV64.site_bounds member).1
    have up := e.upper
    have wrong := congrArg BitVec.toNat bad
    simp [leaf,BitVec.toNat_add] at wrong
    omega
  · intro v hv _ _ r; cases r; exact e.read v (h.stable.nested hv) _ _ .shape
  · intro v hv _ _ r; cases r; exact e.readUnmasked v (h.stable.nested hv) _ _ .shape
  · have := e.recordAligned k lt
    simp [BitVec.toNat_add]; omega
  · intro i _
    exact aligned_offset _ _ (e.rowAligned k lt) (by simp)
  · intro a ha i hi
    exact e.slotApart k lt a ha _ (.inr (.inr (.inr (.inr (region_contains_offset _ e.leafValid i hi)))))
  · intro a ha i hi
    exact e.slotApart k lt a ha _ (.inr (.inr (.inl (region_contains_offset _ e.argValid i
      (by change i < 16; omega)))))
  · intro a ha i hi
    apply e.slotApart k lt a ha
    right; right; right; left
    change c.text.Contains (c.base + BitVec.ofNat 64 112 + BitVec.ofNat 64 i)
    rw [address_offset]
    exact region_contains_offset _ e.textValid _ (by change 112 + i < 128; omega)

end Libp2p.PeerEvict.RISCV64
