import Proofs.FanoutListPhases

namespace Libp2p.FanoutList
open Arm64

variable {a : Args} {m t : Memory} {p x v : Word} {n : Nat}

theorem Scanned.kept (g : Geometry a) (h : Except m t (Scanned a))
    (args : disjoint a.transfer 8 p n) (list : disjoint a.list 262144 p n) :
    Unchanged m t p n := by
  have := g.count
  exact h.region fun y hy d => d.elim (args.flip y hy)
    fun hl => list.flip y hy (hl.within (by omega))

theorem Scanned.control (g : Geometry a) (h : Except m t (Scanned a)) (j : Nat) (lo : 8 ≤ j) (up : j+8 ≤ 48) :
    Unchanged m t (a.transfer+word j) 8 := by
  have sep := separateOffsets (i := 0) (j := j) (m := 8) (n := 8)
    a.transfer (by decide) (by omega) (by omega)
  rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at sep
  exact kept g h sep (g.transferList.flip.right up)

theorem Scanned.retained (g : Geometry a) (h : Except m t (Scanned a)) (r : Retained a m) :
    Retained a t := by
  have top := kept g h (fun x hx => g.transferTopic x (hx.within (by decide))) g.listTopic
  exact r.carry (top.part (i := 304) (by decide)) (control g h 8 (by decide) (by decide))
    (control g h 24 (by decide) (by decide)) (control g h 40 (by decide) (by decide))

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

theorem Marked.ready (e : Marked a (limit a.q) m.read64 m.read32)
    (empty : a.q.previous = 0) : Ready a m := by
  obtain ⟨inputs,size,stamp,counter,stride,refuse,now⟩ := e.finish empty
  exact ⟨⟨stamp,stride,refuse,now⟩,inputs,size,counter⟩

theorem Ready.update (e : Ready a m) (g : Geometry a) (i : Nat) (hi : i ∈ [0,16,32]) (v : Word) :
    Ready a (m.write64 (a.transfer+word i) v) := by
  have fit : i+8 ≤ 48 := by simp at hi; omega
  have rows : Table a m (m.write64 (a.transfer+word i) v) :=
    ⟨keepStore m _ (g.peersTransfer.flip.left fit),keepStore m _ (g.columnTransfer.flip.left fit)⟩
  have topic := keepStore m v (g.transferTopic.left fit)
  have gen := keepStore m v (g.transferDrbg.left fit)
  have ctrl (j : Nat) (hj : j ∈ [8,24,40]) :
      Unchanged m (m.write64 (a.transfer+word i) v) (a.transfer+word j) 8 := by
    simp at hi hj
    exact keepStore m v (separateOffsets _ (by omega) (by omega) (by omega))
  exact ⟨e.toRetained.carry (topic.part (i := 304) (by decide)) (ctrl 8 (by decide))
    (ctrl 24 (by decide)) (ctrl 40 (by decide)),rows.inputs g _ rfl rfl e.inputs,
    (topic.part (i := 296) (by decide)).whole.trans e.size,
    (gen.part (i := 32) (by decide)).whole.trans e.counter⟩

def restore (a : Args) (m : Memory) :=
  ((m.write64 a.transfer (word a.q.count)).write64 (a.transfer+16) 4).write64
    (a.transfer+32) 0xfff0000000000000

theorem Ready.restored (e : Ready a m) (g : Geometry a) :
    Ready a (restore a m) ∧ Candidates.Transfer (restore a m).read64 a.transfer (finalScan a.q) := by
  have cnt := e.update g 0 (by decide) (word a.q.count)
  rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at cnt
  have keep : Ready a (restore a m) :=
    (cnt.update g 16 (by decide) 4).update g 32 (by decide) 0xfff0000000000000
  refine ⟨keep,?_,keep.stride,?_,keep.refuse,RandomBlock.store_load _ _ _,keep.now⟩
  · have off (i : Nat) (hi : i = 16 ∨ i = 32) : disjoint (a.transfer+word i) 8 a.transfer 8 := by
      have h := separateOffsets (i := i) (j := 0) (m := 8) (n := 8) a.transfer
        (by omega) (by decide) (by omega)
      rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at h
      exact h
    unfold restore
    erw [(keepStore _ _ (off 32 (.inr rfl))).whole,(keepStore _ _ (off 16 (.inl rfl))).whole]
    exact RandomBlock.store_load _ _ _
  · unfold restore
    have h := separateOffsets (i := 32) (j := 16) (m := 8) (n := 8)
      a.transfer (by decide) (by decide) (by decide)
    erw [(keepStore _ _ h).whole]
    exact RandomBlock.store_load _ _ _

theorem Ready.output (e : Ready a m) (g : Geometry a)
    (transfer : Candidates.Transfer m.read64 a.transfer (finalScan a.q))
    (h : Except m t (Scanned a))
    (count : t.read64 a.transfer = word (Candidates.reference (finalScan a.q)).length)
    (contents : Candidates.Contents t.read32 a.list (Candidates.reference (finalScan a.q))) :
    Output a t.read64 t.read32 := by
  have keep := Scanned.retained g h e.toRetained
  have topic := Scanned.kept g h (fun x hx => g.transferTopic x (hx.within (by decide))) g.listTopic
  exact ⟨(Scanned.table g h).inputs g _ rfl rfl e.inputs,
    (topic.part (i := 296) (by decide)).whole.trans e.size,keep.stamp,
    ((Scanned.gen g h).part (i := 32) (by decide)).whole.trans e.counter,count,
    keep.stride,(Scanned.control g h 16 (by decide) (by decide)).whole.trans transfer.2.2.1,keep.refuse,
    (Scanned.control g h 32 (by decide) (by decide)).whole.trans transfer.2.2.2.2.1,keep.now,contents⟩

end Libp2p.FanoutList
