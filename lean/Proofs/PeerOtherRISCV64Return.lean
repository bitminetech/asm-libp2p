import Proofs.PeerOtherRISCV64Iteration

namespace Libp2p.PeerOther.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchWord patchByte patchWord_mem_congr execute_return)
open Libp2p.ShellPollSet.RISCV64 (patchWord_outside)

def stored (base physical word : Address) (t : Machine) : Machine :=
  put (patchWord (prepared base 17 t) physical word) .PC (sequentialTarget base 17)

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
    (pc : t.regs.get? .PC = some (sitePC base 17))
    (source : t.regs.get? .x13 = some word) :
    Prefix base stop t [siteObservation base 17 t] (stored base (p.physical output) word t) := by
  let u := prepared base 17 t
  have stableU : Stable p s u := stable.put .nextPC _ rfl
  have out : u.regs.get? .x12 = some output := (stableU.registers .x12 rfl).trans entry.outputPointer
  have value : u.regs.get? .x13 = some word :=
    (prepared_read_other base 17 t .x13 (by decide)).trans source
  have grant := result_vmem_from_RAM (word := word) (entry.write u stableU)
    entry.outputAligned (reg12 _ _ out)
  have effect := storeResult _ _ word (reg13 _ _ value) grant
  have target : (patchWord u (p.physical output) word).regs.get? .nextPC =
      some (sequentialTarget base 17) := by
    simpa [u, patchWord, patchByte, prepared] using read_put t .nextPC (sequentialTarget base 17)
  exact instruction_prefix entry stable image 17 pc effect target

theorem return_prefix {p : Placement} {s t : Machine} {base state query output stop : Address}
    {extent table count : Nat} (entry : Boundary p s base state query output stop extent table count)
    (stable : Stable p s t) (image : ImageMapped (p.view t) base)
    (pc : t.regs.get? .PC = some (sitePC base 19)) :
    Prefix base stop t [siteObservation base 19 t] (jumpAdvanced base 19 t stop) := by
  let u := prepared base 19 t
  have ready : Stable p s u := stable.put .nextPC _ rfl
  have link : u.regs.get? .x1 = some stop := (ready.registers .x1 rfl).trans entry.returnPointer
  obtain ⟨compressed, landing⟩ := entry.profile u ready
  have effect := execute_return u stop (sequentialTarget base 19) link (read_put _ _ _)
    entry.returnEven ⟨compressed, landing⟩
  exact instruction_prefix entry stable image 19 pc effect (read_put _ _ _)

theorem finish {p : Placement} {s t : Machine} {base state query output stop word : Address}
    {extent table count : Nat} (entry : Boundary p s base state query output stop extent table count)
    (stable : Stable p s t) (same : t.mem = s.mem)
    (pc : t.regs.get? .PC = some (sitePC base 17))
    (source : t.regs.get? .x13 = some word) :
    ∃ final trace, FirstReturn base stop t trace final ∧ trace.length = 3 ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧
      final.mem = (patchWord s (p.physical output) word).mem := by
  let st := stored base (p.physical output) word t
  let clear := writeAdvanced base 18 st .x10 0#64
  let final := jumpAdvanced base 19 clear stop
  have kept : Stable p s st := (stable_patch entry (stable.put .nextPC _ rfl) word).put .PC _ rfl
  have imageSt : ImageMapped (p.view st) base :=
    patched_image entry (Stable.codeImage (show (prepared base 17 t).mem = s.mem from same) entry.image) word
  have load : Prefix base stop t [siteObservation base 17 t] st :=
    store_prefix entry stable (Stable.codeImage same entry.image) pc source
  have pcSt : st.regs.get? .PC = some (sitePC base 18) := by
    simpa [st, stored, sequentialTarget, sitePC, siteAt, sites, BitVec.add_assoc] using (read_put (patchWord (prepared base 17 t) (p.physical output) word) .PC (sequentialTarget base 17))
  have zero : Prefix base stop st [siteObservation base 18 st] clear :=
    constant_prefix entry kept imageSt 18 pcSt (.Regidx 10) .x10 (by decide) rfl 0 rfl put10
  have clearStable : Stable p s clear := stable_written _ rfl kept
  have pcClear : clear.regs.get? .PC = some (sitePC base 19) := by
    simpa [clear, sequentialTarget, sitePC, siteAt, sites, BitVec.add_assoc] using pc_written base 18 st .x10 0#64
  have endStep : Prefix base stop clear [siteObservation base 19 clear] final :=
    return_prefix entry clearStable (Stable.codeImage (show clear.mem = st.mem from rfl) imageSt) pcClear
  have path := load.append (zero.append endStep)
  refine ⟨final, _, path [] final (.done final (pc_jumped _ _ _ _)), rfl, stable_jump clearStable, ?_, ?_⟩
  · rw [show final = jumpAdvanced base 19 clear stop from rfl, reg_jumped _ _ _ _ _ (by decide) (by decide)]
    exact read_written_same _ _ _ _ _ (by decide)
  · change (patchWord (prepared base 17 t) (p.physical output) word).mem = _
    exact patchWord_mem_congr _ _ _ _ same

end Libp2p.PeerOther.RISCV64
