import Proofs.FanoutMaintainChange
import Proofs.VarintLengthARM64Concurrency

namespace Libp2p.FanoutMaintain
open Arm64

structure Stale (a : Args) (m : Memory) : Prop where
  flags : m.read64 (a.topic+8) = a.q.flags
  peers : m.read64 (a.topic+312) = a.q.peers
  mesh : m.read64 (a.topic+288) = a.q.mesh
  data : Pending a (if release a.q then m.write64 a.topic 0 else m)

theorem stale {a : Args} {m : Memory} {x : Word} (g : Geometry a)
    (e : Inputs a m.read64 m.read32 m.read8) (old : expired a.q)
    (isolated : ∀ y, covers x 8 y → ¬ a.data y) :
    Stale a ((m.write64 a.transfer 0).write64 x 0) := by
  have rewrite := VarintLength.ARM64.write64_commute m a.transfer x 0 0
    (fun i j eq => isolated _ ⟨i.val,i.isLt,rfl⟩
      ⟨a.transfer,64,by simp [Args.buffers],j.val,by omega,eq⟩)
  rw [rewrite]
  have same : Untouched a m (m.write64 x 0) :=
    fun y hy => Except.store _ _ _ y fun hx => isolated y hx hy
  have pre := same.inputs g e
  have changed : Except (m.write64 x 0) ((m.write64 x 0).write64 a.transfer 0) (Scanned a) :=
    fun y hy => Except.store _ _ _ y (fun hx => hy (.inl hx))
  have top := Scanned.kept g changed
    (fun y hy => g.transferTopic y (hy.within (by decide))) g.listTopic
  obtain ⟨_,flags,mesh,_,peers⟩ := pre.topic
  exact ⟨(top.part (i := 8) (by decide)).whole.trans flags,
    (top.part (i := 312) (by decide)).whole.trans peers,
    (top.part (i := 288) (by decide)).whole.trans mesh,
    Pending.expire g pre old changed (RandomBlock.store_load _ _ _)⟩

end Libp2p.FanoutMaintain
