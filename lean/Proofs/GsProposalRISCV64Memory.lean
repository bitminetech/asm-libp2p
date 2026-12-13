import Proofs.GsProposalRISCV64Locality
import Proofs.ShellSizeRISCV64Boundary

noncomputable section
namespace Libp2p.GsProposal.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine)
open VarintLength.RISCV64 (patchByte patchWord applyPeerWrites applyPeerWrites_regs
  patchWord_commute_peers address_offset mappedBytes_peers region_contains_offset)
open ShellSize.RISCV64 (patchWord_outside)

private theorem add_aligned (base : Address) (offset : Nat)
    (start : base.toNat % 8 = 0) (step : offset % 8 = 0) :
    (base + BitVec.ofNat 64 offset).toNat % 8 = 0 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod,
    Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), start, step]

theorem read_span {p c s} (e : Entry p c s) {a : Address} (allowed : dataReads c a) :
    (a.toNat % 8 = 0) ∧ ∀ j < 8, readSpan c (a + BitVec.ofNat 64 j) := by
  rcases allowed with rfl | rfl | rfl | ⟨v, rfl | rfl⟩
  · refine ⟨add_aligned _ 640 e.aligned.2.1 rfl, ?_⟩
    intro j h
    right; left
    change (⟨c.config, configExtent⟩ : Region).Contains (c.config + BitVec.ofNat 64 640 + BitVec.ofNat 64 j)
    rw [address_offset]
    exact region_contains_offset _ e.configValid _ (by change 640 + j < 696; omega)
  · refine ⟨add_aligned _ 688 e.aligned.2.1 rfl, ?_⟩
    intro j h
    right; left
    change (⟨c.config, configExtent⟩ : Region).Contains (c.config + BitVec.ofNat 64 688 + BitVec.ofNat 64 j)
    rw [address_offset]
    exact region_contains_offset _ e.configValid _ (by change 688 + j < 696; omega)
  · exact ⟨e.aligned.2.2.1, fun j hi => .inr (.inr (region_contains_offset _ e.inputValid j hi))⟩
  · have rowSmall := row_bound v
    refine ⟨add_aligned _ _ e.aligned.1 (by unfold literalOffset; omega), ?_⟩
    intro j hi
    left
    rw [literal, address_offset]
    exact region_contains_offset _ e.codeValid _ (by change 64 + 16 * row v + j < 112; omega)
  · have rowSmall := row_bound v
    have address : literal c v + 8 = c.base + BitVec.ofNat 64 (literalOffset + 16 * row v + 8) :=
      address_offset c.base _ 8
    rw [address]
    refine ⟨add_aligned _ _ e.aligned.1 (by unfold literalOffset; omega), ?_⟩
    intro j hi
    left
    rw [address_offset]
    exact region_contains_offset _ e.codeValid _ (by change 64 + 16 * row v + 8 + j < 112; omega)

theorem write_span {p c s} (e : Entry p c s) {a : Address} (allowed : dataWrites c a) :
    (a.toNat % 8 = 0) ∧ ∀ i < 8, ∃ j : Fin outputBytes,
      p.physical a + BitVec.ofNat 64 i = p.physical c.output + BitVec.ofNat 64 j.val := by
  rcases allowed with rfl | rfl
  · exact ⟨e.aligned.2.2.2, fun i hi => ⟨⟨i, by unfold outputBytes; omega⟩, rfl⟩⟩
  · refine ⟨add_aligned _ 8 e.aligned.2.2.2 rfl, ?_⟩
    intro i hi
    refine ⟨⟨8 + i, by unfold outputBytes; omega⟩, ?_⟩
    change p.physical (c.output + BitVec.ofNat 64 8) + BitVec.ofNat 64 i = _
    rw [e.contiguous 8 (by decide), address_offset]

theorem patch_stable {p c s t} (e : Entry p c s) (stable : Stable p s t)
    {a : Address} (allowed : dataWrites c a) (value : Address) :
    Stable p s (patchWord t (p.physical a) value) := by
  have own (i : Nat) (hi : i < 8) : p.ordinary (p.physical a + BitVec.ofNat 64 i) := by
    obtain ⟨j, addr⟩ := (write_span e allowed).2 i hi
    rw [addr]
    exact e.ordinaryOutput j.val j.isLt
  unfold patchWord
  generalize hx : List.range 8 = indices
  have valid : ∀ i ∈ indices, i < 8 := by rw [← hx]; simp
  clear hx
  induction indices generalizing t with
  | nil => exact stable
  | cons i rest ih =>
    apply ih
    · exact ⟨⟨stable.1.registers, stable.1.tags, stable.1.effects, stable.1.cycles,
        stable.1.choices⟩, stable.2.trans (RAMFrame.insert (own i (valid i (by simp))) _)⟩
    · intro j member
      exact valid j (by simp [member])

theorem patch_code {p c s t} (e : Entry p c s) (loaded : ImageMapped (p.view t) c.base)
    {a : Address} (allowed : dataWrites c a) (value : Address) :
    ImageMapped (p.view (patchWord t (p.physical a) value)) c.base := by
  intro i inside
  have address : readSpan c (c.base + BitVec.ofNat 64 i) :=
    .inl (region_contains_offset _ e.codeValid _ (Nat.lt_trans inside (show image.length < codeExtent by decide +kernel)))
  change ((patchWord t (p.physical a) value).mem[(p.physical
    (c.base + BitVec.ofNat 64 i)).toNat]?).getD 0 = _
  rw [patchWord_outside _ _ _ _ (fun j hj => by
    obtain ⟨k, addr⟩ := (write_span e allowed).2 j hj
    rw [addr]
    exact e.separateOutput _ address _ k.isLt)]
  exact loaded i inside

theorem closed_load {p c s t} (e : Entry p c s) (stable : Stable p s t)
    (loaded : ImageMapped (p.view t) c.base) (i : Fin 18)
    (pc : t.regs.get? .PC = some (sitePC c.base i))
    (src dst : regidx) (r : Register) (rd : .nextPC ≠ r) (encode : Word → RegisterType r) (disp : BitVec 12)
    (instruction : (siteAt i).scalar = .LOAD (disp, src, dst, false, 8))
    (base a : Address) (sum : base + sign_extend (m := 64) disp = a)
    (allowed : dataReads c a)
    (readReg : ∀ u : Machine, u.regs = (prepared c i t).regs →
      (rX_bits src).run u = .ok base u)
    (writeReg : ∀ u : Machine, ∀ value : Word, (wX_bits dst value).run u = .ok () (put u r (encode value))) :
    ClosedSingle p c i t (writeAdvanced c i t r (encode (mappedBytes (p.view t) a 8))) := by
  intro writes safe
  obtain ⟨stable', loaded'⟩ := context_after_peers e stable loaded writes safe
  let u := applyPeerWrites t writes
  have sameRegs : (prepared c i u).regs = (prepared c i t).regs := by
    simp only [u, prepared, put_peers, applyPeerWrites_regs]
  have prep := stable'.put .nextPC (sequential c.base i) rfl
  obtain ⟨status, mode, atStatus, mp, user, translation⟩ := e.dataProfile _ prep
  have shape := read_span e allowed
  have load : (vmem_read src (sign_extend (m := 64) disp) 8 (.Load .Data) false false false).run
      (prepared c i u) = .ok (.Ok (mappedBytes (p.view (prepared c i u)) a 8)) (prepared c i u) :=
    read_operand_from_RAM src status mode atStatus mp user translation
    (e.read _ prep a allowed).ordinary shape.1 (readReg _ sameRegs) sum
    (e.readUnmasked _ prep a allowed)
  have apart (w) (hw : w ∈ writes) (j : Nat) (hj : j < 8) :
      p.physical (a + BitVec.ofNat 64 j) ≠ w.1 := by
    intro hit
    exact (safe w hw).2 (.inl ⟨_, shape.2 j hj, hit⟩)
  have same : mappedBytes (p.view (prepared c i u)) a 8 = mappedBytes (p.view t) a 8 :=
    mappedBytes_peers p t a 8 writes apart
  rw [same] at load
  have handler : (BehaviourPenalty.RISCV64.executeBase (siteAt i).scalar).run (prepared c i u) =
      .ok (.Retire_Success ()) (put (prepared c i u) r (encode (mappedBytes (p.view t) a 8))) := by
    rw [instruction]
    exact execute_load _ _ _ _ _ _ (writeReg _ _) load
  have advanced := actual_step e stable' loaded' i
    (show u.regs.get? .PC = some (sitePC c.base i) by simpa only [u, applyPeerWrites_regs] using pc)
    handler (sequential c.base i) (by simp only [prepared, read_put_other _ _ _ _ rd, read_put])
  simpa only [u, observe_peers, writeAdvanced, prepared, put_peers] using advanced

theorem closed_store {p c s t} (e : Entry p c s) (stable : Stable p s t)
    (loaded : ImageMapped (p.view t) c.base) (i : Fin 18)
    (pc : t.regs.get? .PC = some (sitePC c.base i)) (src dst : regidx) (disp : BitVec 12)
    (instruction : (siteAt i).scalar = .STORE (disp, src, dst, 8))
    (base a value : Address) (sum : base + sign_extend (m := 64) disp = a)
    (allowed : dataWrites c a)
    (pointer : ∀ u : Machine, u.regs = (prepared c i t).regs → (rX_bits dst).run u = .ok base u)
    (valueRead : ∀ u : Machine, u.regs = (prepared c i t).regs → (rX_bits src).run u = .ok value u) :
    ClosedSingle p c i t (stored p c i t a value) := by
  intro writes safe
  obtain ⟨stable', loaded'⟩ := context_after_peers e stable loaded writes safe
  let u := applyPeerWrites t writes
  have sameRegs : (prepared c i u).regs = (prepared c i t).regs := by
    simp only [u, prepared, put_peers, applyPeerWrites_regs]
  have prep := stable'.put .nextPC (sequential c.base i) rfl
  have shape := write_span e allowed
  have written := write_operand_from_RAM (word := value) dst (e.write _ prep _ allowed)
    shape.1 (pointer _ sameRegs) sum
  have handler : (BehaviourPenalty.RISCV64.executeBase (siteAt i).scalar).run (prepared c i u) =
      .ok (.Retire_Success ()) (patchWord (prepared c i u) (p.physical a) value) := by
    rw [instruction]
    exact execute_store_value _ _ _ _ _ _ (valueRead _ sameRegs) written
  have atNext : (patchWord (prepared c i u) (p.physical a) value).regs.get? .nextPC =
      some (sequential c.base i) := by
    simpa [patchWord, patchByte, prepared] using read_put u .nextPC (sequential c.base i)
  have advanced := actual_step e stable' loaded' i
    (show u.regs.get? .PC = some (sitePC c.base i) by simpa only [u, applyPeerWrites_regs] using pc)
    handler (sequential c.base i) atNext
  have apart (w) (hw : w ∈ writes) (j : Nat) (hj : j < 8) :
      w.1 ≠ p.physical a + BitVec.ofNat 64 j := by
    intro hit
    obtain ⟨k, addr⟩ := shape.2 j hj
    exact (safe w hw).2 (.inr ⟨k, addr.symm.trans hit.symm⟩)
  simpa only [u, observe_peers, stored, prepared, put_peers,
    patchWord_commute_peers _ _ _ writes apart] using advanced

end Libp2p.GsProposal.RISCV64
