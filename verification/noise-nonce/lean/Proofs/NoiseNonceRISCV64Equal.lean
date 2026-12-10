import Requirements.NoiseNonceRISCV64Equal

set_option linter.unusedSimpArgs false
namespace Libp2p.NoiseNonce.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1 Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (Machine Frame patchWord patchWord_byte patchByte applyPeerWrites
  applyPeerWrites_regs view_patch_peer)

private theorem patchWord_outside (s : Machine) (a value query : Address)
    (outside : ∀ i < 8, query ≠ a + BitVec.ofNat 64 i) :
    (patchWord s a value).mem[query.toNat]? = s.mem[query.toNat]? := by
  have go (indices : List Nat) (valid : ∀ i ∈ indices, i < 8) (state : Machine) :
      (indices.foldl (fun m i => patchByte m (a + BitVec.ofNat 64 i)
        ((value >>> (8 * i)).setWidth 8)) state).mem[query.toNat]? = state.mem[query.toNat]? := by
    induction indices generalizing state with
    | nil => rfl
    | cons i rest ih =>
      simp only [List.foldl_cons]
      rw [ih (fun j member => valid j (by simp [member]))]
      have apart := outside i (valid i (by simp))
      have different : (a + BitVec.ofNat 64 i).toNat ≠ query.toNat :=
        fun eq => apart (BitVec.eq_of_toNat_eq eq).symm
      simp only [patchByte, Std.ExtHashMap.getElem?_insert, beq_iff_eq, different, if_false]
  exact go (List.range 8) (by simp) s

private theorem output_at {p : Placement} {s u : Machine} {base input out target : Address}
    {inputs : List Region} {output : Region} (entry : Entry p s base input out target inputs output)
    (mem : u.mem = (patchWord (patchWord s (p.physical out) (lowWord (mappedBytes (p.view s) input 8)))
      (p.physical (out + 8)) (highWord (mappedBytes (p.view s) input 8))).mem) :
    outputBytes p s u input out := by
  let n := mappedBytes (p.view s) input 8
  unfold outputBytes
  rw [← words_match_reference]
  apply Vector.ext
  intro i valid
  rw [Vector.getElem_append]
  simp only [outputVector, Vector.getElem_ofFn, wordBytes]
  split
  · rename_i lo
    congr 1
    change (u.mem[(p.physical (out + BitVec.ofNat 64 i)).toNat]?).getD 0 = _
    rw [mem, patchWord_outside]
    · rw [entry.boundary.contiguousOutput out entry.outputLoan i lo, patchWord_byte _ _ _ i lo]
      rfl
    · intro j hi eq
      rw [← entry.boundary.contiguousOutput (out + 8) entry.outputHighLoan j hi] at eq
      have physical := entry.boundary.distinctOutput _ _ (entry.outputLoan i lo) (entry.outputHighLoan j hi) eq
      rw [BitVec.add_assoc] at physical
      have small : BitVec.ofNat 64 i = (8#64) + BitVec.ofNat 64 j := by
        simpa only [BitVec.add_right_inj] using physical
      change BitVec.ofNat 64 i = BitVec.ofNat 64 8 + BitVec.ofNat 64 j at small
      rw [← BitVec.ofNat_add] at small
      have impossible := congrArg BitVec.toNat small
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
        Nat.mod_eq_of_lt (show 8 + j < 2^64 by omega)] at impossible
      omega
  · rename_i hi
    congr 1
    have fit : i - 8 < 8 := by omega
    have address : out + BitVec.ofNat 64 i = (out + 8) + BitVec.ofNat 64 (i - 8) := by
      rw [BitVec.add_assoc]
      change out + BitVec.ofNat 64 i = out + (BitVec.ofNat 64 8 + BitVec.ofNat 64 (i - 8))
      rw [← BitVec.ofNat_add, show 8 + (i - 8) = i by omega]
    change (u.mem[(p.physical (out + BitVec.ofNat 64 i)).toNat]?).getD 0 = _
    rw [address, mem, entry.boundary.contiguousOutput (out + 8) entry.outputHighLoan _ fit,
      patchWord_byte _ _ _ _ fit]
    rfl

private theorem peerByte {p : Placement} {s : Machine} {base input out : Address}
    (writes : List (Address × BitVec 8))
    (safe : ∀ w ∈ writes, PeerSafe p base input out w.1)
    {a : Address} (apart : ∀ w ∈ writes, p.physical a ≠ w.1) :
    (p.view (applyPeerWrites s writes)).byteAt a = (p.view s).byteAt a := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih =>
    change (p.view (applyPeerWrites (patchByte s w.1 w.2) rest)).byteAt a = _
    rw [ih (fun v hv => safe v (by simp [hv])) (fun v hv => apart v (by simp [hv]))]
    exact view_patch_peer p s w.1 a w.2 (apart w (by simp))

private theorem scheduled_output {p : Placement} {s u : Machine} {base input out target : Address}
    {inputs : List Region} {output : Region} (entry : Entry p s base input out target inputs output)
    (writes : List (Address × BitVec 8)) (safe : ∀ w ∈ writes, PeerSafe p base input out w.1)
    (bytes : outputBytes p s u input out) : outputBytes p s (applyPeerWrites u writes) input out := by
  unfold outputBytes at *
  rw [← bytes]
  apply Vector.ext
  intro i valid
  simp only [outputVector, Vector.getElem_ofFn]
  congr 1
  apply peerByte writes safe
  intro w hw eq
  by_cases lo : i < 8
  · rw [entry.boundary.contiguousOutput out entry.outputLoan i lo] at eq
    exact (safe w hw).2.2.2.1 i lo eq.symm
  · have fit : i - 8 < 8 := by omega
    have address : out + BitVec.ofNat 64 i = (out + 8) + BitVec.ofNat 64 (i - 8) := by
      rw [BitVec.add_assoc]
      change out + BitVec.ofNat 64 i = out + (BitVec.ofNat 64 8 + BitVec.ofNat 64 (i - 8))
      rw [← BitVec.ofNat_add, show 8 + (i - 8) = i by omega]
    rw [address, entry.boundary.contiguousOutput (out + 8) entry.outputHighLoan _ fit] at eq
    exact (safe w hw).2.2.2.2 (i - 8) fit eq.symm

private theorem witness {p : Placement} {s : Machine} {base input out target : Address}
    {inputs : List Region} {output : Region} (entry : Entry p s base input out target inputs output) :
    ∃ u, Run p s u base input out target ∧ outputBytes p s u input out ∧
      Frame p output s u ∧ u.regs.get? .x10 = some 0#64 ∧ u.regs.get? .PC = some target ∧
      ClosedReplay base (PeerSafe p base input out) s (trace base input out) u := by
  obtain ⟨u, run, closed, frame, status, ret, mem⟩ :=
    execution entry.boundary entry.codeValid entry.loaded entry.codeAligned entry.pc entry.inputReg
      entry.outputReg entry.linkReg entry.inputAligned entry.outputAligned entry.outputHighAligned
      entry.linkAligned entry.inputLoan entry.outputLoan entry.outputHighLoan
  exact ⟨u, run.toFirstReturn ret entry.returnOutside, output_at entry mem, frame, status, ret, closed⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro p s base input out target inputs output entry
    obtain ⟨u, run, bytes, _⟩ := witness entry
    exact ⟨u, run, bytes⟩
  · intro p s base input out target inputs output entry
    obtain ⟨u, run, _, frame, status, ret, _⟩ := witness entry
    exact ⟨u, run, ret, status, frame.stable.1.registers⟩
  · intro p s base input out target inputs output entry
    obtain ⟨u, run, bytes, frame, _⟩ := witness entry
    exact ⟨u, run, frame, bytes⟩
  · intro p s base input out target inputs output entry
    obtain ⟨u, run, _, _, _, ret, _⟩ := witness entry
    exact ⟨u, run, rfl, ret⟩
  · intro p s base input out target inputs output entry slots size safe
    obtain ⟨u, _, bytes, _, status, ret, closed⟩ := witness entry
    refine ⟨applyPeerWrites u slots.flatten, closed.schedule slots size safe, ?_, ?_,
      scheduled_output entry slots.flatten safe bytes⟩
    · simpa only [applyPeerWrites_regs] using status
    · simpa only [applyPeerWrites_regs] using ret
  · intro p q s t base input out target otherTarget inputs output otherInputs otherOutput
      secondInput secondOut _ _ sameInput sameOut
    rw [sameInput, sameOut]
  · intro p s base input out target inputs output entry
    obtain ⟨u, run, bytes, frame, _⟩ := witness entry
    exact ⟨u, run, frame, bytes⟩
  · refine ⟨by decide, by decide, by decide, ?_⟩
    intro p s base input out target inputs output entry
    obtain ⟨u, run, _, _, _, ret, _⟩ := witness entry
    exact ⟨u, run, rfl, ret⟩
  · intro p s base input out target inputs output entry
    obtain ⟨u, run, _, frame, _⟩ := witness entry
    exact ⟨u, run, frame.stable.1.tags, frame.stable.1.effects, frame.stable.1.cycles, frame.stable.1.choices⟩

end Libp2p.NoiseNonce.RISCV64
