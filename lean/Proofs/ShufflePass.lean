import Proofs.ShuffleRound

namespace Libp2p.Shuffle
open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (Region)
variable {q : Layout} {m t : Memory}

theorem Delta.pass {P : Word → Prop} (d : Delta P m t) (a : q.Access m) : q.Access t :=
  ⟨⟨⟨fun p h => d.write p _ (a.inner.child.dstWrite p h),
     fun p h => d.read p _ (a.inner.child.drbgRead p h),
     fun p h => d.write p _ (a.inner.child.drbgWrite p h),
     fun p h => d.read p _ (a.inner.child.stackRead p h),
     fun p h => d.write p _ (a.inner.child.stackWrite p h)⟩,
    fun p h => d.read p _ (a.inner.localRead p h),
    fun p h => d.write p _ (a.inner.localWrite p h),
    fun p h => d.read p _ (a.inner.read p h),
    fun p h => d.write p _ (a.inner.write p h)⟩,
   fun p h => d.read p _ (a.stackRead p h),fun p h => d.write p _ (a.stackWrite p h),
   fun p h => d.read p _ (a.input p h),fun p h => d.read p _ (a.read p h),
   fun p h => d.write p _ (a.write p h)⟩

theorem Delta.text (d : Delta q.Writes m t) (g : q.Valid) (r : Region) (v : r.Valid)
    (f : ∀ p, r.Contains p → q.Code p) : CellsOnRange t m r.base r.bytes :=
  fun j hj => d.cells _ (g.offText (f _ (caller_region_contains_offset _ v j hj)))

theorem Delta.outer (d : Delta q.Writes m t) (g : q.Valid) :
    CellsOnRange t m q.wrapper.base q.wrapper.bytes :=
  d.text g _ g.wrapper (fun _ h => .inl h)

theorem Delta.below (d : Delta q.Writes m t) (g : q.Valid) :
    CellsOnRange t m q.inner.wrapper.base q.inner.wrapper.bytes :=
  d.text g _ g.inner.wrapper (fun _ h => .inr (.inl h))

theorem Delta.random (d : Delta q.Writes m t) (g : q.Valid) :
    CellsOnRange t m q.inner.child.wrapper.base q.inner.child.wrapper.bytes :=
  d.text g _ g.inner.child.wrapper (fun _ h => .inr (.inr (.inl h)))

theorem Delta.sha (d : Delta q.Writes m t) (g : q.Valid) :
    CellsOnRange t m q.inner.child.callee.base q.inner.child.callee.bytes :=
  d.text g _ g.inner.child.callee (fun _ h => .inr (.inr (.inr h)))

end Libp2p.Shuffle
