import Proofs.FanoutMaintainPhases

namespace Libp2p.FanoutMaintain
open Arm64

variable {a : Args} {m t : Memory} {p x v : Word} {n : Nat}

theorem Scanned.kept (g : Geometry a) (h : Except m t (Scanned a))
    (args : disjoint a.transfer 8 p n) (list : disjoint a.list 262144 p n) :
    Unchanged m t p n := by
  have := g.count
  exact h.region fun y hy d => d.elim (args.flip y hy)
    fun hl => list.flip y hy (hl.within (by omega))

theorem Scanned.control (g : Geometry a) (h : Except m t (Scanned a)) (j : Nat) (lo : 8 ≤ j) (up : j+8 ≤ 64) :
    Unchanged m t (a.transfer+word j) 8 := by
  have sep := separateOffsets (i := 0) (j := j) (m := 8) (n := 8)
    a.transfer (by decide) (by omega) (by omega)
  rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at sep
  exact kept g h sep (g.transferList.flip.right up)

theorem Scanned.retained (g : Geometry a) (h : Except m t (Scanned a)) (r : Retained a m) :
    Retained a t := by
  have top := kept g h (fun x hx => g.transferTopic x (hx.within (by decide))) g.listTopic
  exact ⟨(top.first (by decide)).trans r.used,(top.part (i := 296) (by decide)).whole.trans r.size,
    (control g h 8 (by decide) (by decide)).whole.trans r.stride,
    (control g h 32 (by decide) (by decide)).whole.trans r.floor,
    (control g h 40 (by decide) (by decide)).whole.trans r.now⟩

theorem Scanned.table (g : Geometry a) (h : Except m t (Scanned a)) : Table a m t :=
  ⟨kept g h (fun x hx => g.peersTransfer.flip x (hx.within (by decide))) g.peersList.flip,
    kept g h (fun x hx => g.columnTransfer.flip x (hx.within (by decide))) g.columnList.flip⟩

theorem Scanned.gen (g : Geometry a) (h : Except m t (Scanned a)) : Unchanged m t a.drbg 40 :=
  kept g h (fun x hx => g.transferDrbg x (hx.within (by decide))) g.listDrbg

theorem Choosing.scanned (e : Choosing a m) (g : Geometry a) (h : Except m t (Scanned a))
    (count : t.read64 a.transfer = word (pool a.q).length)
    (contents : Candidates.Contents t.read32 a.list (pool a.q)) : Collected a t :=
  ⟨⟨Scanned.retained g h e.toRetained,(Scanned.table g h).inputs g _ rfl rfl e.inputs,
    (Scanned.gen g h).seed e.seed⟩,contents,count⟩

theorem Reordered.kept (g : Geometry a) (h : Guarded a m t (Reordered a))
    (mem : (p,n) ∈ a.buffers)
    (gen : disjoint a.drbg 40 p n) (list : disjoint a.list 262144 p n) :
    Unchanged m t p n := by
  have := g.count
  exact fun y hy => h y ⟨_,_,mem,hy⟩ fun d => d.elim ((gen.left (i := 32) (k := 8) (by decide)).flip y hy)
    fun hl => list.flip y hy (hl.within (by omega))

theorem Collected.drawn (e : Collected a m) (g : Geometry a) (h : Guarded a m t (Reordered a))
    (count : t.read64 (a.drbg+32) = counterAfter a.q)
    (values : ∀ j, j < limit a.q → t.read32 (a.item j) = permuted a.q j) : Drawn a t := by
  have rows : Table a m t := ⟨Reordered.kept g h (by simp [Args.buffers]) g.peersDrbg.flip g.peersList.flip,
    Reordered.kept g h (by simp [Args.buffers]) g.columnDrbg.flip g.columnList.flip⟩
  exact ⟨e.toRetained.fields (Reordered.kept g h (by simp [Args.buffers]) g.topicDrbg.flip g.listTopic)
    (Reordered.kept g h (by simp [Args.buffers]) g.transferDrbg.flip g.transferList.flip),
    rows.inputs g _ rfl rfl e.inputs,values,count⟩

end Libp2p.FanoutMaintain
