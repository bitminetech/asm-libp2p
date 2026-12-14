import Proofs.IdxAddRISCV64Scalar
import Proofs.IdxAddRISCV64Observations
import Proofs.MuxRstRISCV64Support

namespace Libp2p.IdxAdd.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchByte execute_return applyPeerWrites)
open Libp2p.MuxRst.RISCV64 (patchU32 patchU32_mem_congr patchU32_commute_peers patchU32_outside
  vmem_write_U32 execute_store_U32)

def stored (base physical : Address) (word : BitVec 32) (t : Machine) : Machine :=
  put (patchU32 (prepared base 24 t) physical word) .PC (sequentialTarget base 24)

theorem stable_patch {p : Placement} {s t : Machine} {base state query output stop : Address}
    {count : Nat}
    (entry : Boundary p s base state query output stop count)
    (stable : Stable p s t) (word : BitVec 32) :
    Stable p s (patchU32 t (p.physical output) word) := by
  unfold patchU32
  generalize indicesEq : List.range 4 = indices
  have valid : ∀ i ∈ indices, i < 4 := by rw [← indicesEq]; simp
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
    {count : Nat} (entry : Boundary p s base state query output stop count)
    (loaded : ImageMapped (p.view t) base) (word : BitVec 32) :
    ImageMapped (p.view (patchU32 t (p.physical output) word)) base := by
  intro i bound
  change ((patchU32 t (p.physical output) word).mem[(p.physical (base + BitVec.ofNat 64 i)).toNat]?).getD 0 = _
  have fit : image.length ≤ executableExtent := by decide +kernel
  rw [patchU32_outside _ _ _ _ (entry.outputCodeApart i (by omega))]
  exact loaded i bound

theorem store_prefix {p : Placement} {s t : Machine} {base state query output stop : Address} {word : BitVec 32}
    {count : Nat} (entry : Boundary p s base state query output stop count)
    (stable : Stable p s t) (image : ImageMapped (p.view t) base)
    (pc : t.regs.get? .PC = some (sitePC base 24))
    (ptr : t.regs.get? .x16 = some output) (source : t.regs.get? .x12 = some (word.setWidth 64)) :
    Prefix p base stop state query output count t [siteObservation base 24 t] (stored base (p.physical output) word t) := by
  have target : (patchU32 (prepared base 24 t) (p.physical output) word).regs.get? .nextPC =
      some (sequentialTarget base 24) := by
    simpa [patchU32, patchByte, prepared] using read_put t .nextPC (sequentialTarget base 24)
  apply instruction_prefix entry stable image 24 pc ?_ target
  intro writes safe
  let u := prepared base 24 (applyPeerWrites t writes)
  have stableU : Stable p s u := ((local_context stable image writes safe).1).put .nextPC _ rfl
  have regs := prepared_regs_peers base 24 t writes
  have dest := reg16 u _ (prep_read ptr regs (by decide))
  have val := reg12 u _ (prep_read source regs (by decide))
  have grant := vmem_write_U32 (.Regidx 16) ((word.setWidth 64).setWidth 32)
    (entry.write u stableU) entry.outputAligned dest
  have effect := execute_store_U32 _ _ _ _ _ val grant
  rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq] at effect
  have apart : ∀ w ∈ writes, ∀ i < 4, w.1 ≠ p.physical output + BitVec.ofNat 64 i :=
    fun w h => (safe w h).2.2.2.1
  simpa only [u, prepared, put_peers, patchU32_commute_peers _ _ _ writes apart] using effect

theorem return_prefix {p : Placement} {s t : Machine} {base state query output stop : Address}
    {count : Nat} (entry : Boundary p s base state query output stop count)
    (stable : Stable p s t) (image : ImageMapped (p.view t) base)
    (pc : t.regs.get? .PC = some (sitePC base 26)) :
    Prefix p base stop state query output count t [siteObservation base 26 t] (jumpAdvanced base 26 t stop) := by
  apply instruction_prefix entry stable image 26 pc ?_ (read_put _ _ _)
  intro writes safe
  let u := prepared base 26 (applyPeerWrites t writes)
  have ready : Stable p s u := ((local_context stable image writes safe).1).put .nextPC _ rfl
  have link : u.regs.get? .x1 = some stop := (ready.registers .x1 rfl).trans entry.returnPointer
  obtain ⟨compressed, landing⟩ := entry.profile u ready
  have effect := execute_return u stop (sequentialTarget base 26) link (read_put _ _ _)
    entry.returnEven ⟨compressed, landing⟩
  simpa only [u, prepared, put_peers] using effect

theorem finish {p : Placement} {s t : Machine} {base state query output stop : Address} {word : BitVec 32}
    {count : Nat} (entry : Boundary p s base state query output stop count)
    (stable : Stable p s t) (same : t.mem = s.mem)
    (pc : t.regs.get? .PC = some (sitePC base 24))
    (ptr : t.regs.get? .x16 = some output) (source : t.regs.get? .x12 = some (word.setWidth 64)) :
    ∃ final, ClosedExecution base stop (PeerSafe p base state query output stop count)
      t (exitTrace base output) final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧
      final.mem = (patchU32 s (p.physical output) word).mem := by
  let st := stored base (p.physical output) word t
  let clear := writeAdvanced base 25 st .x10 0#64
  let final := jumpAdvanced base 26 clear stop
  have kept : Stable p s st := (stable_patch entry (stable.put .nextPC _ rfl) word).put .PC _ rfl
  have imageSt : ImageMapped (p.view st) base :=
    patched_image entry (Stable.codeImage (show (prepared base 24 t).mem = s.mem from same) entry.image) word
  have load : Prefix p base stop state query output count t [siteObservation base 24 t] st :=
    store_prefix entry stable (Stable.codeImage same entry.image) pc ptr source
  have pcSt : st.regs.get? .PC = some (sitePC base 25) := by
    simpa [st, stored, sequentialTarget, sitePC, siteAt, sites, BitVec.add_assoc] using (read_put (patchU32 (prepared base 24 t) (p.physical output) word) .PC (sequentialTarget base 24))
  have zero : Prefix p base stop state query output count st [siteObservation base 25 st] clear :=
    constant_prefix entry kept imageSt 25 pcSt (.Regidx 10) .x10 (by decide) rfl 0 rfl put10
  have clearStable : Stable p s clear := stable_written _ rfl kept
  have pcClear : clear.regs.get? .PC = some (sitePC base 26) := by
    simpa [clear, sequentialTarget, sitePC, siteAt, sites, BitVec.add_assoc] using pc_written base 25 st .x10 0#64
  have endStep : Prefix p base stop state query output count clear [siteObservation base 26 clear] final :=
    return_prefix entry clearStable (Stable.codeImage (show clear.mem = st.mem from rfl) imageSt) pcClear
  have path := load.append (zero.append endStep)
  rw [observe24 base output t ptr, observe_quiet base 25 st (by decide),
    observe_quiet base 26 clear (by decide)] at path
  refine ⟨final, path [] final (.done final (pc_jumped _ _ _ _)), stable_jump clearStable, ?_, ?_⟩
  · rw [show final = jumpAdvanced base 26 clear stop from rfl, reg_jumped _ _ _ _ _ (by decide) (by decide)]
    exact read_written_same _ _ _ _ _ (by decide)
  · change (patchU32 (prepared base 24 t) (p.physical output) word).mem = _
    exact patchU32_mem_congr _ _ _ _ same

end Libp2p.IdxAdd.RISCV64
