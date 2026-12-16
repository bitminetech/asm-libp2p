import Proofs.GSSendPartialRISCV64Transfer
import Proofs.GSSendPartialRISCV64Spills
noncomputable section
namespace Libp2p.GSSendPartial.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



theorem outerImage (e : Boundary c p s) (d : Delta p c.full s t)
    {x : Address} (hx : c.protected x) : (p.view t).byteAt x = (p.view s).byteAt x :=
  d.view (fun _ h => e.fullApart _ h x hx)

theorem reload (e : Boundary c p s) (d : Delta p c.full s t) :
    ImageMapped (p.view t) c.base := by
  intro i hi
  have len : image.length ≤ executableExtent := by decide +kernel
  exact (outerImage e d (.inl (region_contains_offset _ e.textValid i
    (Nat.lt_of_lt_of_le hi len)))).trans (e.image _ hi)

theorem carry {m n : Machine} (e : Boundary c p s) {P : Address → Prop}
    (d : Delta p P m n) (inc : ∀ x, P x → c.full x) {a : Word}
    (here : ∀ x, SeenFind.AtByte a 8 x → c.owned x)
    (away : ∀ x, SeenFind.AtByte a 8 x → ¬P x) : loadWord p n a = loadWord p m a := by
  apply mapped_equal
  intro i hi
  apply d.view
  intro x hx eq
  have ha : SeenFind.AtByte a 8 (a+BitVec.ofNat 64 i) := ⟨⟨i,hi⟩,rfl⟩
  exact away _ ha ((e.fullInjective _ _ (.inl (here _ ha)) (inc _ hx) eq).symm ▸ hx)
theorem Stable.viaReserve (st : Stable p s t) (leaf : GSRpc.RISCV64.Stable p t u) :
    Stable p s u := by
  apply st.trans
  refine ⟨fun r h => leaf.registers r ?_,leaf.tags,leaf.effects,leaf.cycles,leaf.choices,leaf.ordinary⟩
  cases r <;> first | rfl | contradiction



theorem reserveBoundary (e : Boundary c p s) (a : ReserveArgs c p s t)
    (d : Delta p c.full s t) (v : GSRpc.Valid (rpc c.q))
    (fields : GSRpc.Inputs (loadWord p (saved c p s)) c.state c.input (rpc c.q)) :
    GSRpc.RISCV64.Boundary c.reserve p t := by
  have env := e.reserveLayout
  refine ⟨a.pc,
    a.state,
    a.arg,
    a.sp,
    a.ra,
    v,
    env.textValid,
    env.leafValid,
    env.frameValid,
    env.space,
    env.heapValid,
    env.argValid,
    ?_,
    ?_,
    env.leafEven,
    env.resumeEven,
    env.resumeOutside,
    env.resume,
    env.disjoint,
    env.even,
    env.returnEven,
    env.returnOutside,
    env.stateAligned,
    env.inputAligned,
    env.stackAligned,
    ?_,
    env.resumeExecutable,
    fun _ h => env.profile _ (a.stable.viaReserve h),
    fun _ h => env.fetch _ (a.stable.viaReserve h),
    fun _ h => env.fetchLeaf _ (a.stable.viaReserve h),
    fun _ h => env.multiply _ (a.stable.viaReserve h),
    env.distinct,
    fun _ h => env.read _ (a.stable.viaReserve h),
    fun _ h => env.readUnmasked _ (a.stable.viaReserve h),
    fun _ h => env.dataProfile _ (a.stable.viaReserve h),
    fun _ h => env.write _ (a.stable.viaReserve h),
    fun _ h => env.writeByte _ (a.stable.viaReserve h),
    env.contiguous,
    env.ordinary,
    env.injective,
    env.apart⟩
  · intro j hj
    have fit : GSRpc.RISCV64.image.length ≤ GSRpc.RISCV64.executableExtent := by decide +kernel
    have text := region_contains_offset _ env.textValid j (Nat.lt_of_lt_of_le hj fit)
    exact (outerImage e d (.inr (.inl text))).trans (env.image _ hj)
  · intro j hj
    have fit : GSAlloc.RISCV64.image.length ≤ GSAlloc.RISCV64.executableExtent := by decide +kernel
    have text := region_contains_offset _ env.leafValid j (Nat.lt_of_lt_of_le hj fit)
    exact (outerImage e d (.inr (.inr (.inl text)))).trans (env.callee _ hj)
  · change GSRpc.Inputs (loadWord p t) c.state c.input (rpc c.q)
    rw [sameRead p a.mem]
    exact fields
theorem Stable.viaPublish (st : Stable p s t) (leaf : GSPush.RISCV64.Stable p t u) :
    Stable p s u := by
  apply st.trans
  refine ⟨fun r h => leaf.registers r ?_,leaf.tags,leaf.effects,leaf.cycles,leaf.choices,leaf.ordinary⟩
  cases r <;> first | rfl | contradiction



theorem publishBoundary (e : Boundary c p s) (a : PublishArgs c p s t)
    (d : Delta p c.full s t) (v : GSPush.Valid c.q.push)
    (fields : GSPush.Inputs (loadWord p (filled c p s)) c.state c.input c.q.push) :
    GSPush.RISCV64.Boundary c.publish p t := by
  have env := e.publishLayout
  refine ⟨a.pc,
    a.state,
    a.arg,
    a.sp,
    a.ra,
    v,
    env.textValid,
    env.leafValid,
    env.frameValid,
    env.space,
    env.heapValid,
    env.argValid,
    ?_,
    ?_,
    env.leafEven,
    env.resumeEven,
    env.resumeOutside,
    env.resume,
    env.disjoint,
    env.even,
    env.returnEven,
    env.returnOutside,
    env.stateAligned,
    env.inputAligned,
    env.stackAligned,
    ?_,
    env.resumeExecutable,
    fun _ h => env.profile _ (a.stable.viaPublish h),
    fun _ h => env.fetch _ (a.stable.viaPublish h),
    fun _ h => env.fetchLeaf _ (a.stable.viaPublish h),
    fun _ h => env.multiply _ (a.stable.viaPublish h),
    env.requestSpan,
    env.receiptValid,
    env.distinct,
    fun _ h => env.read _ (a.stable.viaPublish h),
    fun _ h => env.readUnmasked _ (a.stable.viaPublish h),
    fun _ h => env.dataProfile _ (a.stable.viaPublish h),
    fun _ h => env.write _ (a.stable.viaPublish h),
    env.contiguous,
    env.ordinary,
    env.injective,
    env.apart⟩
  · intro j hj
    have fit : GSPush.RISCV64.image.length ≤ GSPush.RISCV64.executableExtent := by decide +kernel
    have text := region_contains_offset _ env.textValid j (Nat.lt_of_lt_of_le hj fit)
    exact (outerImage e d (.inr (.inr (.inr (.inl text))))).trans (env.image _ hj)
  · intro j hj
    have fit : HeapFree.RISCV64.image.length ≤ HeapFree.RISCV64.executableExtent := by decide +kernel
    have text := region_contains_offset _ env.leafValid j (Nat.lt_of_lt_of_le hj fit)
    exact (outerImage e d (.inr (.inr (.inr (.inr (.inl text)))))).trans (env.callee _ hj)
  · change GSPush.Inputs (loadWord p t) c.state c.input c.q.push
    rw [sameRead p a.mem]
    exact fields

end Libp2p.GSSendPartial.RISCV64
