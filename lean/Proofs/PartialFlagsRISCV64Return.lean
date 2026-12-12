import Proofs.PartialFlagsRISCV64Path
import Proofs.SeenDeliveredRISCV64Shared

namespace Libp2p.PartialFlags.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Libp2p.SeenDelivered.RISCV64 (result_vmem_from_RAM)
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchWord patchByte patchWord_mem_congr execute_return applyPeerWrites patchWord_commute_peers)
open Libp2p.ShellPollSet.RISCV64 (patchWord_outside)

private abbrev r : BitVec 5 → regidx := .Regidx

def stored (base physical word : Address) (i : Fin 27) (t : Machine) : Machine :=
  put (patchWord (prepared base i t) physical word) .PC (sequentialTarget base i)

theorem stable_patch {p : Placement} {s t : Machine} {base state query output stop : Address}
    {data : CallData}
    (entry : Boundary p s base state query output stop data)
    (stable : Stable p s t) (word : Address) :
    Stable p s (patchWord t (p.physical output) word) := by
  unfold patchWord
  generalize indicesEq : List.range 8 = indices
  have valid : ∀ i ∈ indices, i < 8 := by rw [← indicesEq]; simp
  clear indicesEq
  induction indices generalizing t with
  | nil => exact stable
  | cons i rest ih =>
    apply ih
    · have inOutput := entry.ordinaryOutput i (valid i (by simp))
      rw [entry.contiguous i (valid i (by simp))] at inOutput
      exact ⟨stable.registers, stable.tags, stable.effects, stable.cycles, stable.choices,
        stable.memory.trans (RAMFrame.insert inOutput _)⟩
    · intro j member
      exact valid j (by simp [member])

theorem patched_image {p : Placement} {s t : Machine} {base state query output stop : Address}
    {data : CallData} (entry : Boundary p s base state query output stop data)
    (loaded : ImageMapped (p.view t) base) (word : Address) :
    ImageMapped (p.view (patchWord t (p.physical output) word)) base := by
  intro i bound
  change ((patchWord t (p.physical output) word).mem[(p.physical (base + BitVec.ofNat 64 i)).toNat]?).getD 0 = _
  have fit : image.length ≤ executableExtent := by decide +kernel
  rw [patchWord_outside _ _ _ _ (entry.outputCodeApart i (by omega))]
  exact loaded i bound

private theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : Machine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl

private theorem run_pure {α : Type} (a : α) (m : Machine) :
    (pure a : SailM α).run m = .ok a m := rfl

theorem storeResult (s t : Machine) (src : regidx) (word : BitVec 64)
    (known : (rX_bits src).run s = .ok word s)
    (write : (vmem_write (r 12) 0#64 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) t) :
    (executeScalar (.STORE (0, src, r 12, 8))).run s = .ok (.Retire_Success ()) t := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb word ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = word := by
    change (word.extractLsb' 0 64).setWidth 64 = word
    rw [BitVec.setWidth_eq, BitVec.extractLsb'_eq_self]
  change (execute_STORE 0 (src) (r 12) 8).run s = _
  simp only [execute_STORE, run_bind, run_pure, width, known]
  erw [low, write]
  rfl

theorem store_prefix {p : Placement} {s t : Machine} {base state query output stop word : Address}
    {data : CallData} (entry : Boundary p s base state query output stop data)
    (stable : Stable p s t) (image : ImageMapped (p.view t) base)
    (i : Fin 27) (pc : t.regs.get? .PC = some (sitePC base i))
    (src : regidx) (encoded : (siteAt i).scalar = .STORE (0, src, .Regidx 12, 8))
    (source : ∀ u : Machine, u.regs = (prepared base i t).regs → (rX_bits src).run u = .ok word u) :
    Prefix p base stop state query output data t [siteObservation base i t]
      (stored base (p.physical output) word i t) := by
  have target : (patchWord (prepared base i t) (p.physical output) word).regs.get? .nextPC =
      some (sequentialTarget base i) := by
    simpa [patchWord, patchByte, prepared] using read_put t .nextPC (sequentialTarget base i)
  apply instruction_prefix entry stable image i pc ?_ target
  intro writes safe
  let u := prepared base i (applyPeerWrites t writes)
  have stableU : Stable p s u := ((local_context stable image writes safe).1).put .nextPC _ rfl
  have out : u.regs.get? .x12 = some output := (stableU.registers .x12 rfl).trans entry.outputPointer
  have readOutput : (rX_bits (.Regidx 12)).run u = .ok output u := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, TopicTidy.RISCV64.run_read u .x12 output out]
  have grant := result_vmem_from_RAM (word := word) (entry.write u stableU)
    entry.outputAligned readOutput
  have effect := storeResult _ _ src word (source u (prepared_regs_peers base i t writes)) grant
  have apart : ∀ w ∈ writes, ∀ j < 8, w.1 ≠ p.physical output + BitVec.ofNat 64 j :=
    fun w h => (safe w h).2.2.2.1
  rw [encoded]
  simpa only [u, prepared, put_peers, patchWord_commute_peers _ _ _ writes apart] using effect

theorem return_prefix {p : Placement} {s t : Machine} {base state query output stop : Address}
    {data : CallData} (entry : Boundary p s base state query output stop data)
    (stable : Stable p s t) (image : ImageMapped (p.view t) base)
    (pc : t.regs.get? .PC = some (sitePC base 26)) :
    Prefix p base stop state query output data t [siteObservation base 26 t] (jumpAdvanced base 26 t stop) := by
  apply instruction_prefix entry stable image 26 pc ?_ (read_put _ _ _)
  intro writes safe
  let u := prepared base 26 (applyPeerWrites t writes)
  have ready : Stable p s u := ((local_context stable image writes safe).1).put .nextPC _ rfl
  have link : u.regs.get? .x1 = some stop := (ready.registers .x1 rfl).trans entry.returnPointer
  obtain ⟨compressed, landing, _⟩ := entry.profile u ready
  have effect := execute_return u stop (sequentialTarget base 26) link (read_put _ _ _)
    entry.returnEven ⟨compressed, landing⟩
  simpa only [u, prepared, put_peers] using effect

theorem store_stable {p : Placement} {s t : Machine} {base state query output stop : Address}
    {data : CallData} (entry : Boundary p s base state query output stop data)
    (stable : Stable p s t) (i : Fin 27) (word : Address) :
    Stable p s (stored base (p.physical output) word i t) :=
  (stable_patch entry (stable.put .nextPC _ rfl) word).put .PC _ rfl

theorem store_pc (base location word : Address) (i : Fin 27) (t : Machine) :
    (stored base location word i t).regs.get? .PC = some (sequentialTarget base i) :=
  read_put _ _ _

end Libp2p.PartialFlags.RISCV64
