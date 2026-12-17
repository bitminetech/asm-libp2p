import Proofs.ShellDropRISCV64Scalar

import Proofs.QEventRISCV64Support
import Proofs.ShellConnEventReference

namespace Libp2p.ShellDrop.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open ShellConnEvent
variable {err : Address} {l : Lease}

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
set_option maxRecDepth 4500
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

open Libp2p.VarintLength.RISCV64 (patchWord patchByte patchWord_mem_congr execute_return applyPeerWrites patchWord_commute_peers)
open Libp2p.ShellPollSet.RISCV64 (patchWord_outside)

def stored (i : Fin 29) (base physical word : Address) (t : Machine) : Machine :=
  put (patchWord (prepared base i t) physical word) .PC (sequentialTarget base i)

theorem stable_patch {p : Placement} {s t : Machine} {base state query output stop : Address}
    {q : Request}
    (entry : Boundary p s base state query err stop q l)
    (ok : Fits q) (field : Slot state query q output)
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
    · have inOutput := entry.ordinaryOutput ok output field i (valid i (by simp))
      exact ⟨stable.registers, stable.tags, stable.effects, stable.cycles, stable.choices,
        stable.memory.trans (RAMFrame.insert inOutput _)⟩
    · intro j member
      exact valid j (by simp [member])

theorem patched_image {p : Placement} {s t : Machine} {base state query output stop : Address}
    {q : Request} (entry : Boundary p s base state query err stop q l)
    (ok : Fits q) (field : Slot state query q output)
    (loaded : ImageMapped (p.view t) base) (word : Address) :
    ImageMapped (p.view (patchWord t (p.physical output) word)) base := by
  intro i bound
  change ((patchWord t (p.physical output) word).mem[(p.physical (base + BitVec.ofNat 64 i)).toNat]?).getD 0 = _
  have fit : image.length ≤ executableExtent := by decide +kernel
  rw [patchWord_outside _ _ _ _ (entry.outputCodeApart ok output field i (by omega))]
  exact loaded i bound

theorem aligned_target {state query output : Address} {q : Request}
    (valid : Valid q) (aligned : state.toNat % 8 = 0) (entry : query.toNat % 8 = 0)
    (field : Slot state query q output) : output.toNat % 8 = 0 := by
  have a := valid.aligned
  have c := valid.whole
  cases field <;> first | assumption | simp [dest, Request.cursor, BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega

theorem patch_regs (s : Machine) (physical v : Address) :
    (patchWord s physical v).regs = s.regs := by rfl

theorem store_prefix {p : Placement} {s t : Machine} {base state query output stop word ptr : Address}
    {q : Request} (entry : Boundary p s base state query err stop q l)
    (ok : Fits q) (field : Slot state query q output) (i : Fin 29) (live : Live p s base t i)
    (src dst : regidx) (disp : BitVec 12)
    (shape : (siteAt i).scalar = .STORE (disp,src,dst,8))
    (effective : ptr + sign_extend (m := 64) disp = output)
    (pointer : ∀ u : Machine, u.regs = (prepared base i t).regs → (rX_bits dst).run u = .ok ptr u)
    (known : ∀ u : Machine, u.regs = (prepared base i t).regs → (rX_bits src).run u = .ok word u) :
    Prefix p base stop state query err q t [siteObservation base i t] (stored i base (p.physical output) word t) := by
  have target : (patchWord (prepared base i t) (p.physical output) word).regs.get? .nextPC =
      some (sequentialTarget base i) := by
    rw [patch_regs]
    exact read_put _ _ _
  apply instruction_prefix entry live.stable live.image i live.pc ?_ target
  intro writes safe
  let u := prepared base i (applyPeerWrites t writes)
  have stableU : Stable p s u := ((local_context live.stable live.image writes safe).1).put .nextPC _ rfl
  have regs := prepared_regs_peers base i t writes
  have grant := QEvent.RISCV64.output_vmem (value := word) disp effective
    (entry.write ok output field u stableU) (aligned_target entry.valid entry.stateAligned entry.queryAligned field) (pointer u regs)
  have effect := QEvent.RISCV64.execute_store_value u _ word src dst disp (known u regs) grant
  have apart : ∀ w ∈ writes, ∀ k < 8, w.1 ≠ p.physical output + BitVec.ofNat 64 k :=
    fun w h => (safe w h).2.2.2.1 ok output field
  rw [shape]
  simpa only [u, prepared, put_peers, patchWord_commute_peers _ _ _ writes apart] using effect

theorem Live.stored_next {p : Placement} {s t : Machine} {base state query output stop : Address}
    {q : Request} {i j : Fin 29} (live : Live p s base t i)
    (entry : Boundary p s base state query err stop q l) (ok : Fits q) (field : Slot state query q output)
    (v : Address) (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    Live p s base (stored i base (p.physical output) v t) j := by
  have ready : Stable p s (prepared base i t) := live.stable.put .nextPC _ rfl
  have code : ImageMapped (p.view (prepared base i t)) base := live.image
  refine ⟨(stable_patch entry ok field ready v).put .PC _ rfl, ?_, ?_⟩
  · exact patched_image entry ok field code v
  · rw [stored, read_put, sequentialTarget, sitePC, sitePC, BitVec.add_assoc, ← BitVec.ofNat_add, next]

theorem return_prefix {p : Placement} {s t : Machine} {base state query stop : Address}
    {q : Request} (entry : Boundary p s base state query err stop q l)
    (i : Fin 29) (shape : (siteAt i).scalar = .JALR (0, .Regidx 1, .Regidx 0))
    (stable : Stable p s t) (image : ImageMapped (p.view t) base)
    (pc : t.regs.get? .PC = some (sitePC base i)) :
    Prefix p base stop state query err q t [siteObservation base i t] (jumpAdvanced base i t stop) := by
  apply instruction_prefix entry stable image i pc ?_ (read_put _ _ _)
  intro writes safe
  let u := prepared base i (applyPeerWrites t writes)
  have ready : Stable p s u := ((local_context stable image writes safe).1).put .nextPC _ rfl
  have link : u.regs.get? .x1 = some stop := (ready.registers .x1 rfl).trans entry.returnPointer
  obtain ⟨compressed, landing⟩ := entry.profile u ready
  have effect := execute_return u stop (sequentialTarget base i) link (read_put _ _ _)
    entry.returnEven ⟨compressed, landing⟩
  rw [shape]
  simpa only [u, prepared, put_peers] using effect


end Libp2p.ShellDrop.RISCV64
