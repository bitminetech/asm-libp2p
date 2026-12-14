import Proofs.OutDropARM64Trace

namespace Libp2p.OutDrop.ARM64

open Arm64
open MplexHeader (Span subspan)
open Copy.ARM64 (DataAccess)
open QEvent.ARM64 (x1 x2)

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

private theorem span8 {word : Addr} {n : Nat} (atLeast : 8 ≤ n) (i : Fin 8) :
    Span word n (word + BitVec.ofNat 64 i.val) :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt atLeast, rfl⟩

private theorem wrapperAccess (base : Addr) (s : State) (i : Nat) {access : DataAccess}
    (member : access ∈ (wrapperEvent base s i).2)
    (store : i = 21 → accepts (length s) (count s)) :
    ∀ j : Fin access.count, Authorized s (access.address + BitVec.ofNat 64 j.val) access.write := by
  have stack (slotIndex : Fin 12) (writes : Bool) (j : Fin 8) :
      Authorized s (slot s slotIndex.val + BitVec.ofNat 64 j.val) writes := by
    exact Or.inl (slotSpan s slotIndex (span8 (by decide) j))
  unfold wrapperEvent at member
  split at member <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  all_goals try contradiction
  all_goals
    rcases member with rfl | rfl
  all_goals
    intro j
    first
    | exact stack 0 _ j
    | exact stack 1 _ j
    | exact stack 2 _ j
    | exact stack 3 _ j
    | exact stack 4 _ j
    | exact stack 5 _ j
    | exact stack 6 _ j
    | exact stack 7 _ j
    | exact stack 9 _ j
    | exact stack 10 _ j
    | exact Or.inr (Or.inl (span8 (by decide) j))
    | exact Or.inr (Or.inr (span8 (by decide) j))
    | exact Or.inr ⟨store rfl, Or.inl (span8 (by decide) j)⟩

private theorem exactPlan {base : Addr} {s : State} (valid : accepts (length s) (count s)) :
    Copy.ARM64.callPlan (calleeState base s) =
      (0, some (state s + 8#64 + BitVec.ofNat 64 (count s), state s + 8#64, update s)) := by
  unfold Copy.ARM64.callPlan
  rw [Copy.wordPlan_exact, job_exact valid, copy_plan valid]
  change (0, some (BitVec.ofNat 64 ((state s + 8#64).toNat + count s),
    BitVec.ofNat 64 (state s + 8#64).toNat, update s)) = _
  rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem spanFromWithin {a : Addr} {p : Addr} {bound offset : Nat}
    (q : Copy.Within p.toNat bound (a.toNat + offset)) :
    Span p bound (a + BitVec.ofNat 64 offset) := by
  let i := a.toNat + offset - p.toNat
  have eq : a.toNat + offset = p.toNat + i := by unfold Copy.Within at q; unfold i; omega
  refine ⟨i, by unfold Copy.Within at q; unfold i; omega, ?_⟩
  have bits := congrArg (BitVec.ofNat 64) eq
  simpa only [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq] using bits

private theorem copyAccess {base : Addr} {s : State} (e : Entry base s)
    (valid : accepts (length s) (count s)) {event : Event}
    (seen : event ∈ Copy.ARM64.callTrace (callee base) (calleeState base s))
    {access : DataAccess} (member : access ∈ event.2) :
    ∀ i : Fin access.count, Authorized s (access.address + BitVec.ofNat 64 i.val) access.write := by
  let t := calleeState base s
  have dst : t.readReg64 .x2 = state s + 8#64 := rfl
  have dict : t.readReg64 .x0 = slot s 2 := rfl
  have raw := Copy.ARM64.callAccess (copyEntry e) seen member
  intro i
  cases flag : access.write
  · have facts := raw i.val i.isLt
    unfold Copy.ARM64.AccessWithin at raw
    simp only [flag, Bool.false_eq_true, if_false] at facts
    change _ ∧ (Copy.Within (t.readReg64 .x0).toNat 48 _ ∨ Copy.ARM64.accessSource t 0 capacity _) at facts
    rcases facts.2 with desc | src
    · rw [dict] at desc
      exact .inl (subspan (offset := 16) (by decide : 16+48≤96) (spanFromWithin desc))
    · unfold Copy.ARM64.accessSource at src
      rw [show t = calleeState base s from rfl, descriptor] at src
      change Copy.Within (t.readReg64 .x2).toNat capacity _ at src
      rw [dst] at src
      exact .inr (.inr (subspan (offset := 8) (by omega) (spanFromWithin src)))
  · have bound : (update s).toNat = length s - count s := by
      unfold update
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
      have := valid.2
      unfold capacity at this
      omega
    have srcNat : (state s + 8#64 + BitVec.ofNat 64 (count s)).toNat =
        (state s).toNat + 8 + count s := by
      have := e.stateFits
      rw [BitVec.toNat_add, payload_nat e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt, Nat.mod_eq_of_lt]
      all_goals have := valid.1; have := valid.2; omega
    have srcFit : (state s + 8#64 + BitVec.ofNat 64 (count s)).toNat +
        (length s-count s) < 2^64 := by
      rw [srcNat]
      have := e.stateFits
      have := valid.1
      have := valid.2
      omega
    have dstFit : (state s + 8#64).toNat + (length s-count s) < 2^64 := by
      rw [payload_nat e]
      have := e.stateFits
      have := valid.2
      omega
    unfold Copy.ARM64.callTrace at seen
    rw [exactPlan valid, List.mem_append] at seen
    rcases seen with descriptorLog | outcome
    · have onlyRead : access.write = false := by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp descriptorLog
        obtain ⟨off, _, same⟩ := List.mem_map.mp member
        exact congrArg DataAccess.write same |>.symm
      rw [flag] at onlyRead
      contradiction
    · simp only [Copy.ARM64.outcomeEvents, bound, List.mem_append] at outcome
      rcases outcome with bytes | exit
      · have payload := Copy.ARM64.mixedAccess srcFit dstFit bytes member i.val i.isLt
        simp only [flag, if_true] at payload
        exact .inr ⟨valid, .inr (spanFromWithin payload)⟩
      · simp only [Copy.ARM64.exitEvents, List.mem_cons, List.not_mem_nil, or_false] at exit
        rcases exit with rfl | rfl <;> cases member

theorem memoryClaim : MemoryClaim := by
  intro base s e
  obtain ⟨t, run, _, _, _, perm, frame⟩ := alwaysRetires e
  refine ⟨t, run, ?_, frame, perm⟩
  intro event seen access touched i
  unfold trace at seen
  split at seen
  · obtain ⟨j, member, rfl⟩ := List.mem_map.mp seen
    exact wrapperAccess base s j touched (by intro h; subst j; simp at member) i
  split at seen
  · obtain ⟨j, member, rfl⟩ := List.mem_map.mp seen
    exact wrapperAccess base s j touched (by intro h; subst j; simp at member) i
  rename_i size order
  have valid : accepts (length s) (count s) := ⟨Nat.le_of_not_gt order, Nat.le_of_not_gt size⟩
  simp only [List.mem_append] at seen
  rcases seen with (initial | copy) | final
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp initial
    exact wrapperAccess base s j touched (fun _ => valid) i
  · exact copyAccess e valid copy touched i
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp final
    exact wrapperAccess base s j touched (fun _ => valid) i

end Libp2p.OutDrop.ARM64
