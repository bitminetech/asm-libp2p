import Proofs.IpCountRISCV64Iteration

namespace Libp2p.IpCount.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchWord patchByte patchWord_mem_congr execute_return applyPeerWrites patchWord_commute_peers)
open Libp2p.ShellPollSet.RISCV64 (patchWord_outside)

def stored (base physical word : Address) (t : Machine) : Machine :=
  put (patchWord (prepared base 21 t) physical word) .PC (sequentialTarget base 21)

theorem stable_patch {p : Placement} {s t : Machine} {base state query output stop : Address}
    {extent table count : Nat}
    (entry : Boundary p s base state query output stop extent table count)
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
    {extent table count : Nat} (entry : Boundary p s base state query output stop extent table count)
    (loaded : ImageMapped (p.view t) base) (word : Address) :
    ImageMapped (p.view (patchWord t (p.physical output) word)) base := by
  intro i bound
  change ((patchWord t (p.physical output) word).mem[(p.physical (base + BitVec.ofNat 64 i)).toNat]?).getD 0 = _
  have fit : image.length ≤ executableExtent := by decide +kernel
  rw [patchWord_outside _ _ _ _ (entry.outputCodeApart i (by omega))]
  exact loaded i bound

theorem store_prefix {p : Placement} {s t : Machine} {base state query output stop word : Address}
    {extent table count : Nat} (entry : Boundary p s base state query output stop extent table count)
    (stable : Stable p s t) (image : ImageMapped (p.view t) base)
    (pc : t.regs.get? .PC = some (sitePC base 21))
    (source : t.regs.get? .x16 = some word) :
    Prefix p base stop state query output table count t [siteObservation base 21 t] (stored base (p.physical output) word t) := by
  have target : (patchWord (prepared base 21 t) (p.physical output) word).regs.get? .nextPC =
      some (sequentialTarget base 21) := by
    simpa [patchWord, patchByte, prepared] using read_put t .nextPC (sequentialTarget base 21)
  apply instruction_prefix entry stable image 21 pc ?_ target
  intro writes safe
  let u := prepared base 21 (applyPeerWrites t writes)
  have stableU : Stable p s u := ((local_context stable image writes safe).1).put .nextPC _ rfl
  have out : u.regs.get? .x12 = some output := (stableU.registers .x12 rfl).trans entry.outputPointer
  have regs := prepared_regs_peers base 21 t writes
  have value : u.regs.get? .x16 = some word := by
    rw [show u.regs = _ from regs]
    exact (prepared_read_other base 21 t .x16 (by decide)).trans source
  have grant := result_vmem_from_RAM (word := word) (entry.write u stableU)
    entry.outputAligned (reg12 _ _ out)
  have effect := storeResult _ _ word (reg16 _ _ value) grant
  have apart : ∀ w ∈ writes, ∀ i < 8, w.1 ≠ p.physical output + BitVec.ofNat 64 i :=
    fun w h => (safe w h).2.2.2.1
  simpa only [u, prepared, put_peers, patchWord_commute_peers _ _ _ writes apart] using effect

theorem return_prefix {p : Placement} {s t : Machine} {base state query output stop : Address}
    {extent table count : Nat} (entry : Boundary p s base state query output stop extent table count)
    (stable : Stable p s t) (image : ImageMapped (p.view t) base)
    (pc : t.regs.get? .PC = some (sitePC base 23)) :
    Prefix p base stop state query output table count t [siteObservation base 23 t] (jumpAdvanced base 23 t stop) := by
  apply instruction_prefix entry stable image 23 pc ?_ (read_put _ _ _)
  intro writes safe
  let u := prepared base 23 (applyPeerWrites t writes)
  have ready : Stable p s u := ((local_context stable image writes safe).1).put .nextPC _ rfl
  have link : u.regs.get? .x1 = some stop := (ready.registers .x1 rfl).trans entry.returnPointer
  obtain ⟨compressed, landing⟩ := entry.profile u ready
  have effect := execute_return u stop (sequentialTarget base 23) link (read_put _ _ _)
    entry.returnEven ⟨compressed, landing⟩
  simpa only [u, prepared, put_peers] using effect

theorem finish {p : Placement} {s t : Machine} {base state query output stop word : Address}
    {extent table count : Nat} (entry : Boundary p s base state query output stop extent table count)
    (stable : Stable p s t) (same : t.mem = s.mem)
    (pc : t.regs.get? .PC = some (sitePC base 21))
    (source : t.regs.get? .x16 = some word) :
    ∃ final, ClosedExecution base stop (PeerSafe p base state query output stop table count)
      t (exitTrace base output) final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧
      final.mem = (patchWord s (p.physical output) word).mem := by
  let st := stored base (p.physical output) word t
  let clear := writeAdvanced base 22 st .x10 0#64
  let final := jumpAdvanced base 23 clear stop
  have kept : Stable p s st := (stable_patch entry (stable.put .nextPC _ rfl) word).put .PC _ rfl
  have imageSt : ImageMapped (p.view st) base :=
    patched_image entry (Stable.codeImage (show (prepared base 21 t).mem = s.mem from same) entry.image) word
  have load : Prefix p base stop state query output table count t [siteObservation base 21 t] st :=
    store_prefix entry stable (Stable.codeImage same entry.image) pc source
  have pcSt : st.regs.get? .PC = some (sitePC base 22) := by
    simpa [st, stored, sequentialTarget, sitePC, siteAt, sites, BitVec.add_assoc] using (read_put (patchWord (prepared base 21 t) (p.physical output) word) .PC (sequentialTarget base 21))
  have zero : Prefix p base stop state query output table count st [siteObservation base 22 st] clear :=
    constant_prefix entry kept imageSt 22 pcSt (.Regidx 10) .x10 (by decide) rfl 0 rfl put10
  have clearStable : Stable p s clear := stable_written _ rfl kept
  have pcClear : clear.regs.get? .PC = some (sitePC base 23) := by
    simpa [clear, sequentialTarget, sitePC, siteAt, sites, BitVec.add_assoc] using pc_written base 22 st .x10 0#64
  have endStep : Prefix p base stop state query output table count clear [siteObservation base 23 clear] final :=
    return_prefix entry clearStable (Stable.codeImage (show clear.mem = st.mem from rfl) imageSt) pcClear
  have path := load.append (zero.append endStep)
  have outT := (stable.registers .x12 rfl).trans entry.outputPointer
  rw [observe21 base output t outT, observe_quiet base 22 st (by decide),
    observe_quiet base 23 clear (by decide)] at path
  refine ⟨final, path [] final (.done final (pc_jumped _ _ _ _)), stable_jump clearStable, ?_, ?_⟩
  · rw [show final = jumpAdvanced base 23 clear stop from rfl, reg_jumped _ _ _ _ _ (by decide) (by decide)]
    exact read_written_same _ _ _ _ _ (by decide)
  · change (patchWord (prepared base 21 t) (p.physical output) word).mem = _
    exact patchWord_mem_congr _ _ _ _ same

end Libp2p.IpCount.RISCV64
