import Proofs.FanoutMaintainPending

namespace Libp2p.FanoutMaintain
open Arm64
variable {a : Args} {m t : Memory}

theorem Untouched.inputs (h : Untouched a m t) (g : Geometry a)
    (e : Inputs a m.read64 m.read32 m.read8) : Inputs a t.read64 t.read32 t.read8 := by
  have tab : Table a m t := ⟨h.buffer (by simp [Args.buffers]),h.buffer (by simp [Args.buffers])⟩
  have top := h.buffer (p := a.topic) (n := 456) (by simp [Args.buffers])
  have req := h.buffer (p := a.transfer) (n := 64) (by simp [Args.buffers])
  obtain ⟨⟨cnt,st,need,reject,floor,now⟩,deg,ttl⟩ := e.header
  obtain ⟨used,flags,mesh,last,peers⟩ := e.topic
  exact ⟨tab.inputs g _ rfl rfl e.peers,
    ⟨⟨(req.first (by decide)).trans cnt,(req.part (i := 8) (by decide)).whole.trans st,
       (req.part (i := 16) (by decide)).whole.trans need,
       (req.part (i := 24) (by decide)).whole.trans reject,
       (req.part (i := 32) (by decide)).whole.trans floor,
       (req.part (i := 40) (by decide)).whole.trans now⟩,
     (req.part (i := 48) (by decide)).whole.trans deg,(req.part (i := 56) (by decide)).whole.trans ttl⟩,
    ⟨(top.first (by decide)).trans used,(top.part (i := 8) (by decide)).whole.trans flags,
      (top.part (i := 288) (by decide)).whole.trans mesh,
      (top.part (i := 304) (by decide)).whole.trans last,
      (top.part (i := 312) (by decide)).whole.trans peers⟩,
    (h.buffer (by simp [Args.buffers])).seed e.seed⟩

theorem Untouched.before (h : Untouched a m t) (g : Geometry a) (e : Before a m) :
    Before a t := by
  have tab : Table a m t := ⟨h.buffer (by simp [Args.buffers]),h.buffer (by simp [Args.buffers])⟩
  exact ⟨e.toRetained.fields (h.buffer (by simp [Args.buffers])) (h.buffer (by simp [Args.buffers])),
    tab.inputs g _ rfl rfl e.inputs,(h.buffer (by simp [Args.buffers])).seed e.seed⟩

theorem Before.updated (g : Geometry a) (e : Before a m)
    (i : Nat) (hi : i ∈ [0,16,24]) (v : Word) : Before a (m.write64 (a.transfer+word i) v) := by
  simp at hi
  have fit : i+8 ≤ 64 := by omega
  have tab : Table a m (m.write64 (a.transfer+word i) v) :=
    ⟨keepStore m _ (g.peersTransfer.flip.left fit),keepStore m _ (g.columnTransfer.flip.left fit)⟩
  have top := keepStore m v (g.transferTopic.left fit)
  have gen := keepStore m v (g.transferDrbg.left fit)
  have keep (j : Nat) (hj : j ∈ [8,32,40]) :
      Unchanged m (m.write64 (a.transfer+word i) v) (a.transfer+word j) 8 := by
    simp at hj
    exact keepStore _ _ (separateOffsets _ (by omega) (by omega) (by omega))
  exact ⟨⟨(top.first (by decide)).trans e.used,(top.part (i := 296) (by decide)).whole.trans e.size,
    (keep 8 (by decide)).whole.trans e.stride,(keep 32 (by decide)).whole.trans e.floor,
    (keep 40 (by decide)).whole.trans e.now⟩,
    tab.inputs g _ rfl rfl e.inputs,gen.seed e.seed⟩

def refill (a : Args) (m : Memory) :=
  ((m.write64 a.transfer (word a.q.count)).write64 (a.transfer+16) 0).write64 (a.transfer+24) 4

theorem Before.choose (g : Geometry a) (e : Before a m) : Choosing a (refill a m) := by
  let m1 := m.write64 a.transfer (word a.q.count)
  let m2 := m1.write64 (a.transfer+16) 0
  have first : Before a m1 := by
    simpa only [m1,show word 0 = 0#64 from rfl,BitVec.add_zero] using
      updated g e 0 (by decide) (word a.q.count)
  have next : Before a m2 := updated g first 16 (by decide) 0
  have done : Before a (refill a m) := updated g next 24 (by decide) 4
  have sep (i : Nat) (hi : 8 ≤ i) (lo : i+8 ≤ 64) : disjoint (a.transfer+word i) 8 a.transfer 8 := by
    simpa [word] using separateOffsets (i := i) (j := 0) (m := 8) (n := 8) a.transfer
      (by omega) (by decide) (by omega)
  have count := (keepStore m2 4 (sep 24 (by decide) (by decide))).whole.trans
    ((keepStore m1 0 (sep 16 (by decide) (by decide))).whole.trans
      (RandomBlock.store_load m a.transfer (word a.q.count)))
  have need := (keepStore m2 4 (separateOffsets (i := 24) (j := 16) (m := 8) (n := 8)
    a.transfer (by decide) (by decide) (by decide))).whole.trans
      (RandomBlock.store_load m1 (a.transfer+16) 0)
  exact ⟨done,count,done.stride,need,RandomBlock.store_load _ _ _,done.floor,done.now⟩

theorem deficitWord (q : Request) (h : (retained q).length < goal q) :
    word (goal q) - word (retained q).length = word (deficit q) := by
  unfold deficit word
  apply (BitVec.add_left_inj (BitVec.ofNat 64 (retained q).length)).mp
  rw [BitVec.sub_add_cancel,← BitVec.ofNat_add,Nat.sub_add_cancel (Nat.le_of_lt h)]

end Libp2p.FanoutMaintain
