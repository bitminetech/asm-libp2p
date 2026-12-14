import Proofs.AppStreamRISCV64Fields

noncomputable section

namespace Libp2p.AppStream.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine executeScalar)
open MplexHeader.RISCV64 (Outside physicalApart)
open ConnHandle.RISCV64 (read_x1 read_x2 read_x5 write_x1 write_x5)
open VarintLength.RISCV64 (applyPeerWrites applyPeerWrites_regs put_peers region_contains_offset)

variable [placement : Placement] [inner : Stream.RISCV64.Placement]
variable {c : Call} {p : Mapping} {s t u : Machine} {i j : Fin 23}

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

open VarintLength.RISCV64 (patchWord patchWord_commute_peers)
open ShellPollSet.RISCV64 (patchWord_outside)

omit placement inner in
private theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : Machine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl
omit placement inner in
private theorem run_pure {α : Type} (a : α) (m : Machine) :
    (pure a : SailM α).run m = .ok a m := rfl

omit placement inner in
theorem execute_output_store (s after : Machine) (src : regidx) (imm : BitVec 12)
    (word : BitVec 64) (known : (rX_bits src).run s = .ok word s)
    (write : (vmem_write (.Regidx 6) (imm.signExtend 64) 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) after) :
    (execute_STORE imm src (.Regidx 6) 8).run s = .ok (.Retire_Success ()) after := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb word ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = word := by
    change (word.extractLsb' 0 64).setWidth 64 = word
    rw [BitVec.setWidth_eq, BitVec.extractLsb'_eq_self]
  simp only [execute_STORE, run_bind, run_pure, width, known]
  erw [low, write]
  rfl

omit placement inner in
theorem output_write_from_RAM {s : Machine} {sp offset address physical word : Address}
    (ram : Libp2p.VarintLength.RISCV64.OrdinaryWordWrite s address physical) (aligned : address.toNat % 8 = 0)
    (pointer : s.regs.get? .x6 = some sp) (effective : sp + offset = address) :
    (vmem_write (.Regidx 6#5) offset 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) (Libp2p.VarintLength.RISCV64.patchWord s physical word) := by
  have read : (rX_bits (.Regidx 6#5)).run s = .ok sp s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x6 sp pointer]
  have unmasked := ram.unmasked
  have writes  := Libp2p.VarintLength.RISCV64.virtualWordWrite ram aligned word
  simp only [EStateM.run] at read unmasked writes
  simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, read, effective, unmasked, writes,
    SailME.run, PreSail.PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
    ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]

omit placement inner in
theorem outSpan (valid : c.out.Valid) : Span c.out c.output 8 :=
  fun j hj => region_contains_offset _ valid j hj


theorem Boundary.patchResult {c : Call} {p : Mapping} {s t : Machine} (e : Boundary c p s)
    (loaded : Loaded c p t) (value : Address) :
    Loaded c p (patchWord t (p.physical c.output) value) := by
  have unchanged (text : Region) (apart : physicalApart p c.out text)
      (address : Address) (isText : text.Contains address) :
      (p.view (patchWord t (p.physical c.output) value)).byteAt address = (p.view t).byteAt address := by
    change ((patchWord t (p.physical c.output) value).mem[(p.physical address).toNat]?).getD 0 =
      (t.mem[(p.physical address).toNat]?).getD 0
    rw [patchWord_outside]
    intro j hj eq
    have apart' := apart _ (outSpan e.outValid j hj) address isText
    apply apart'
    rw [e.contiguous c.output (.inr rfl) j hj]
    exact eq.symm
  constructor
  · intro i hi
    rw [unchanged c.text e.outputText _ (region_contains_offset _ e.textValid i (by
      rw [image_length] at hi; change i < 64; omega))]
    exact loaded.wrapper i hi
  · intro i hi
    have length : Stream.RISCV64.image.length = 38 := Stream.RISCV64.image_length
    have member : c.streamText.Contains (leaf c.base + BitVec.ofNat 64 i) :=
      region_contains_offset _ e.streamTextValid i (by rw [length] at hi; change i < 40; omega)
    rw [unchanged c.streamText e.outputStream _ member]
    exact loaded.stream i hi
  · intro i hi
    have length : Slot.RISCV64.image.length ≤ Slot.RISCV64.executableExtent := by decide +kernel
    have member : c.slotText.Contains (Stream.RISCV64.leaf (leaf c.base) + BitVec.ofNat 64 i) :=
      region_contains_offset _ e.slotTextValid i (by change i < Slot.RISCV64.executableExtent; omega)
    rw [unchanged c.slotText e.outputSlot _ member]
    exact loaded.slot i hi


theorem outputStore (b : Boundary c p s) (a : Active c p s t 18)
    (out : t.regs.get? .x6 = some c.output) (value : t.regs.get? .x7 = some (c.result p s)) :
    ClosedStep c p (c.live p s) 18 t (storeAdvanced p c.base 18 t c.output (c.result p s)) := by
  refine ⟨by simp only [observed, wrapperEvent, out, Option.map_some], ?_⟩
  intro writes safe
  let m := applyPeerWrites t writes
  let z := prepare c.base 18 m
  have ready := b.peerReady a.stable a.loaded _ a.pc writes safe
  have st : Stable p s z := ready.1.put .nextPC _ rfl
  have ptr : z.regs.get? .x6 = some c.output := by
    unfold z m
    rw [prepare_read (by decide), applyPeerWrites_regs]
    exact out
  have src : z.regs.get? .x7 = some (c.result p s) := by
    unfold z m
    rw [prepare_read (by decide), applyPeerWrites_regs]
    exact value
  have write := output_write_from_RAM (word := c.result p s) (offset := (0#12).signExtend 64)
    (b.write z st _ (.inr rfl)) b.outputAligned ptr (BitVec.add_zero _)
  have result := execute_output_store z _ (r 7) 0 _ (read_x7 _ _ src) write
  have step := ready.2.2.retire result (sequential c.base 18) (read_put _ _ _)
  have apart : ∀ w ∈ writes, ∀ j < 8, w.1 ≠ p.physical c.output + BitVec.ofNat 64 j := by
    intro w hw j hj hit
    exact (safe w hw).2 c.out (by simp [Call.loans]) _ (outSpan b.outValid j hj)
      ((b.contiguous _ (.inr rfl) j hj).trans hit.symm)
  unfold storeAdvanced
  simpa only [z, m, prepare_peers, patchWord_commute_peers _ _ _ writes apart, put_peers] using step

end Libp2p.AppStream.RISCV64
