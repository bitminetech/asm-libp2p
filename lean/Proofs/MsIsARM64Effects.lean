import Proofs.MsIsARM64Schedule

namespace Libp2p.MsIs.ARM64

open Arm64 Discv5.Baseline
open ByteComparison.ARM64 (platform)
open VarintLength.ARM64 (ambient write8_perm)
open MplexHeader (Span Disjoint)

set_option maxHeartbeats 3000000 in
set_option linter.unusedSimpArgs false in
theorem preservesInstruction (base : Address) (s : State) (i : Site) :
    Stable s ((program base).evalInst instructions[i.val]! s) := by
  have members : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11 ∨ i.val = 12 ∨ i.val = 13 ∨ i.val = 14 ∨ i.val = 15 ∨ i.val = 16 ∨ i.val = 17 ∨ i.val = 18 ∨ i.val = 19 := by omega
  rcases members with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
  all_goals rw [eq]
  all_goals
    have away (r : BitVec 5) (kept : 19 ≤ r.toNat ∧ r.toNat < 29) (k : BitVec 5) (scratch : k.toNat < 19 ∨ 29 ≤ k.toNat) : r ≠ k := by
      intro equal
      rw [equal] at kept
      omega
    simp [Stable, platform, ambient, instructions, Program.evalInst, execInstWithSvc,
      checkAddrSPAligned, evalAddrMode, AddrMode.baseReg, checkRegSPAligned, extendVal,
      State.advancePC, State.setPC, State.setStatus, State.setMem, State.setPState, State.readReg,
      State.readReg64, State.writeReg, State.writeReg64,
      RegFile.read, RegFile.write, execStp, execAddSubImm, execAddSubShift, execMoveWide,
      execLogicalShift, execLdp, execLdr, execStr]
    all_goals
      repeat' split <;> simp_all [Stable, platform, ambient, State.advancePC, State.setPC,
        State.setStatus, State.setMem, State.setPState, State.readReg64, State.writeReg64,
        RegFile.read, RegFile.write]
    all_goals
      intro r low high
      simp (disch := decide) [away r ⟨low, high⟩]

theorem Step.stable {base : Address} {s t : State} {e : ByteEquality.ARM64.Event}
    (one : Step base s t e) : Stable s t := by
  cases one with
  | wrapper localStep =>
    cases localStep with
    | fetched i => exact preservesInstruction base s i
  | compare inner =>
    cases inner with
    | @wrapper i _ _ raw =>
      obtain ⟨_, _, _, rfl⟩ := raw
      have keep := ByteComparison.ARM64.preservesInstruction (callee base) s i
      rw [getElem!_pos ByteComparison.ARM64.instructions i.val i.isLt] at keep
      exact ⟨keep.1, fun r limits => keep.2 r ⟨by omega, limits.2⟩⟩
    | @callee i _ _ raw =>
      cases raw with
      | exec =>
        have keep := ByteEquality.ARM64.preservesInstruction
          (ByteComparison.ARM64.callee (callee base)) s i
        rw [getElem!_pos ByteEquality.ARM64.instructions i.val i.isLt] at keep
        exact ⟨congrArg (fun s : State => {s with sp := 0}) keep.1,
          fun r limits => keep.2 r (by omega)⟩

theorem Run.stable {base : Address} {s t : State} {es : List ByteEquality.ARM64.Event}
    (run : Run base es s t) : Stable s t := by
  induction run with
  | done => exact ⟨rfl, fun _ _ => rfl⟩
  | next one _ later =>
    exact ⟨later.1.trans one.stable.1,
      fun r limits => (later.2 r limits).trans (one.stable.2 r limits)⟩

theorem memoryFrame {base : Address} {s : State} (entry : Entry base s) {a : Address}
    (stack : ¬ (protectedStack s).Contains a) (out : ¬ (resultRegion s).Contains a) :
    (finalMemory base s).read8 a = s.mem.read8 a := by
  have singleton (x : Address) (h : Span a 1 x) : x = a := by
    obtain ⟨i, hi, rfl⟩ := h
    have zero : i = 0 := by omega
    simp [zero]
  have outsideStack : Disjoint a 1 (protectedStack s).base 80 :=
    fun x hx hit => stack (singleton x hx ▸ spanContains (stackValid entry) hit)
  have outsideOut : Disjoint a 1 (output s) 8 :=
    fun x hx hit => out (singleton x hx ▸ spanContains entry.resultValid hit)
  have contains : Span a 1 a := ⟨0, by decide, by simp⟩
  have normalized (k : Nat) : (written s k).read8 a = s.mem.read8 a :=
    MplexHeader.ARM64.Memory.Agree.read8 (writtenAgree outsideStack outsideOut a contains)
  unfold finalMemory
  split
  · have apart : Disjoint a 1 (protectedStack s).base 16 := by
      intro x hx hit
      obtain ⟨i, hi, place⟩ := hit
      exact outsideStack x hx ⟨i, by omega, place⟩
    exact (MplexHeader.ARM64.Memory.Agree.read8 (comparatorAgrees (base := base) apart outsideOut a contains)).trans (normalized 9)
  · exact normalized 3

theorem memoryPerm {base : Address} {s : State} (a : Address) :
    (finalMemory base s).perm a = s.mem.perm a := by
  have foldPerm (L : List Write) (m : Memory) : (L.foldl writeOne m).perm a = m.perm a := by
    induction L generalizing m with
    | nil => rfl
    | cons w ws ih =>
      simp only [List.foldl_cons, ih, writeOne, Memory.write64, write8_perm]
  unfold finalMemory
  split
  · rw [ByteComparison.ARM64.output_permissions]
    change (callMemory s).perm a = _
    rw [← writtenCall]
    exact foldPerm _ _
  · exact foldPerm _ _

end Libp2p.MsIs.ARM64
