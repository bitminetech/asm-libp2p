import Proofs.PeerReleaseRISCV64Scalar
import Proofs.PeerReleaseRISCV64Observations
import Proofs.MuxRstRISCV64Support

namespace Libp2p.PeerRelease.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchByte execute_return applyPeerWrites)
open Libp2p.MuxRst.RISCV64 (patchU32 patchU32_mem_congr patchU32_commute_peers patchU32_outside
  virtualU32Write OrdinaryU32Write)
open Sail.ConcurrencyInterfaceV1.PreSail
set_option maxHeartbeats 5500000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

theorem vmem_write_U32 {s : Machine} {ptr physical : Address}
    (dst : regidx) (value : BitVec 32) (ram : OrdinaryU32Write s (ptr + 4#64) physical)
    (aligned : (ptr + 4#64).toNat % 4 = 0)
    (read : (rX_bits dst).run s = .ok ptr s) :
    (vmem_write dst 4#64 4 value (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchU32 s physical value) := by
  have unmasked := ram.unmasked
  have writes := virtualU32Write ram aligned value
  simp only [EStateM.run] at read unmasked writes
  simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, read, unmasked, writes,
    SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
    ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]

private theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : Machine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl

private theorem run_pure {α : Type} (a : α) (m : Machine) :
    (pure a : SailM α).run m = .ok a m := rfl

theorem execute_store_U32 (s after : Machine) (word : BitVec 64) (src dst : regidx)
    (known : (rX_bits src).run s = .ok word s)
    (write : (vmem_write dst 4#64 4 (word.setWidth 32) (.Store .Data) false false false).run s =
      .ok (.Ok true) after) : (execute_STORE 4 src dst 4).run s = .ok (.Retire_Success ()) after := by
  have width : ((PreSail.assert (4 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb word ((Int.ofNat (4 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 4) =
      word.setWidth 32 := by rfl
  simp only [execute_STORE, run_bind, run_pure, width, known]
  erw [low]
  have disp : sign_extend (m := 64) (4#12) = 4#64 := rfl
  erw [disp, write]
  rfl

theorem state_owned {q : Request} {query out : Address}
    (i : Nat) (hi : i < 4) : Owned q query out (out + 4 + BitVec.ofNat 64 i) :=
  .inl ⟨4 + i, by omega, by simp [BitVec.ofNat_add, BitVec.add_assoc]⟩

def storedState (base physical : Address) (word : BitVec 32) (t : Machine) : Machine :=
  put (patchU32 (prepared base 1 t) physical word) .PC (sequentialTarget base 1)

theorem stable_state {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request}
    (entry : Boundary p s base state query out stop q)
    (stable : Stable p s t) (word : BitVec 32) :
    Stable p s (patchU32 t (p.physical (out + 4)) word) := by
  unfold patchU32
  generalize indicesEq : List.range 4 = indices
  have valid : ∀ i ∈ indices, i < 4 := by rw [← indicesEq]; simp
  clear indicesEq
  induction indices generalizing t with
  | nil => exact stable
  | cons i rest ih =>
    apply ih
    · have inOutput := entry.ordinaryOutput _ (state_owned i (valid i (by simp)))
      rw [entry.stateContiguous i (valid i (by simp))] at inOutput
      exact ⟨stable.registers, stable.tags, stable.effects, stable.cycles, stable.choices,
        stable.memory.trans (RAMFrame.insert inOutput _)⟩
    · intro j member
      exact valid j (by simp [member])

theorem state_image {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (entry : Boundary p s base state query out stop q)
    (loaded : ImageMapped (p.view t) base) (word : BitVec 32) :
    ImageMapped (p.view (patchU32 t (p.physical (out + 4)) word)) base := by
  intro i bound
  change ((patchU32 t (p.physical (out + 4)) word).mem[(p.physical (base + BitVec.ofNat 64 i)).toNat]?).getD 0 = _
  have fit : image.length ≤ executableExtent := by decide +kernel
  have apart (j : Nat) (hj : j < 4) :
      p.physical (base + BitVec.ofNat 64 i) ≠ p.physical (out + 4) + BitVec.ofNat 64 j := by
    rw [← entry.stateContiguous j hj]
    exact entry.outputCodeApart _ (state_owned j hj) i (by omega)
  rw [patchU32_outside _ _ _ _ apart]
  exact loaded i bound

theorem state_prefix {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (entry : Boundary p s base state query out stop q)
    (stable : Stable p s t) (image : ImageMapped (p.view t) base)
    (pc : t.regs.get? .PC = some (sitePC base 1))
    (ptr : t.regs.get? .x12 = some out) :
    Prefix p base stop state query out q t [siteObservation base 1 t] (storedState base (p.physical (out + 4)) 0 t) := by
  have target : (patchU32 (prepared base 1 t) (p.physical (out + 4)) 0).regs.get? .nextPC =
      some (sequentialTarget base 1) := by
    simpa [patchU32, patchByte, prepared] using read_put t .nextPC (sequentialTarget base 1)
  apply instruction_prefix entry stable image 1 pc ?_ target
  intro writes safe
  let u := prepared base 1 (applyPeerWrites t writes)
  have stableU : Stable p s u := ((local_context stable image writes safe).1).put .nextPC _ rfl
  have regs := prepared_regs_peers base 1 t writes
  have dest := reg12 u _ (prep_read ptr regs (by decide))
  have val : (rX_bits (.Regidx 0)).run u = .ok 0#64 u := rfl
  have grant := vmem_write_U32 (.Regidx 12) ((0#64).setWidth 32)
    (entry.writeState u stableU) entry.stateFieldAligned dest
  have effect := execute_store_U32 _ _ _ _ _ val grant
  have apart : ∀ w ∈ writes, ∀ i < 4, w.1 ≠ p.physical (out + 4) + BitVec.ofNat 64 i :=
    fun w h i hi => by
      rw [← entry.stateContiguous i hi]
      exact (safe w h).2.2.2.1 _ (state_owned i hi)
  simpa only [u, prepared, put_peers, patchU32_commute_peers _ _ _ writes apart] using effect

end Libp2p.PeerRelease.RISCV64
