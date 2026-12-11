import Proofs.VarintGetRISCV64Payload
import Proofs.VarintGetRISCV64Terminal

namespace Libp2p.VarintGet.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def loopSites : Nat → Nat → List UInt8 → List Index
  | _, _, [] => [6, 26, 27]
  | 0, original, byte :: _ => [6, 7, 8, 9, 10] ++ tenthSites (original - 9) byte
  | slots + 1, original, byte :: rest =>
    ([6, 7, 8, 9, 10] ++ payloadSites byte) ++
      if byte.toNat < 128 then [] else loopSites slots original rest

set_option maxHeartbeats 750000 in
theorem execute_loop {p : Placement} {initial : Machine} {base source extent output stop : Address}
    (bound slots index original : Nat) (acc : Address) (rest : List UInt8) (s : Machine)
    (boundary : Boundary p initial base source extent output stop bound)
    (ctx : Context p initial s base) (call : LoopInput p s base source output stop bound index original acc rest)
    (counts : index + slots = 9) :
    ∃ events final, Path p base stop s final events ∧
      Finish final base output stop (stagedLoop slots index acc (original - index) rest) ∧
      events.length ≤ 14 + 12 * slots ∧ accesses events = prefixAccesses source index (reads slots rest) ∧
      fetches events = fetchTrace base (loopSites slots original rest) := by
  induction slots generalizing index rest acc s with
  | zero =>
    have last : index = 9 := by omega
    subst index
    cases rest with
    | nil =>
      obtain ⟨events, final, path, finish, len, data, code⟩ :=
        exhausted_path p initial s base source extent output stop bound 9 original acc boundary ctx call
      exact ⟨events, final, path, finish, by omega, data, code⟩
    | cons byte rest =>
      obtain ⟨pre, t, path, read, len, data, code⟩ :=
        read_prefix p initial s base source extent output stop bound 9 original acc byte rest boundary ctx call
      let origWord := BitVec.ofNat 64 original
      have observableLen : origWord = 10 ↔ original - 9 = 1 := by
        constructor
        · intro eq
          have n := congrArg BitVec.toNat eq
          change (BitVec.ofNat 64 original).toNat = _ at n
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt call.originalFit] at n
          change original = 10 at n
          omega
        · intro eq
          have len : original = 10 := by omega
          change BitVec.ofNat 64 original = _
          rw [len]
          rfl
      have unmodified := read.kept
      obtain ⟨tail, final, follow, finish, tailLen, tailTrace, tailCode⟩ :=
        tenth_path boundary (ctx.after path) (by simpa only [if_pos rfl] using read.pc)
          byte acc origWord (original - 9) read.byte
          ((unmodified .x15 ⟨by decide, by decide⟩ (by decide) (by decide)).trans call.acc)
          read.count ((unmodified .x16 ⟨by decide, by decide⟩ (by decide) (by decide)).trans call.ten)
          ((unmodified .x17 ⟨by decide, by decide⟩ (by decide) (by decide)).trans call.origReg) observableLen
          ((unmodified .x12 ⟨by decide, by decide⟩ (by decide) (by decide)).trans call.out)
          ((unmodified .x1 ⟨by decide, by decide⟩ (by decide) (by decide)).trans call.ret) rest
      refine ⟨pre ++ tail, final, path.append follow, finish, ?_, ?_, ?_⟩
      · rw [List.length_append]
        omega
      · rw [accesses_append, data, tailTrace, List.append_nil]
        rfl
      · rw [fetches_append, code, tailCode, loopSites, fetchTrace_append]
  | succ slots ih =>
    cases rest with
    | nil =>
      obtain ⟨events, final, path, finish, len, data, code⟩ :=
        exhausted_path p initial s base source extent output stop bound index original acc boundary ctx call
      exact ⟨events, final, path, finish, by omega, data, code⟩
    | cons byte rest =>
      have fit : index < 9 := by omega
      obtain ⟨pre, t, path, read, len, data, code⟩ :=
        read_prefix p initial s base source extent output stop bound index original acc byte rest boundary ctx call
      have unmodified := read.kept
      have pcT : atPC base 11 t := by
        have atRead := read.pc
        simpa only [if_neg (by omega : index ≠ 9)] using atRead
      obtain ⟨groupEvents, u, group, effects, groupLen, groupTrace, groupCode⟩ := payload_group boundary (ctx.after path) pcT byte index acc fit
        read.byte ((unmodified .x14 ⟨by decide, by decide⟩ (by decide) (by decide)).trans call.shift)
        ((unmodified .x15 ⟨by decide, by decide⟩ (by decide) (by decide)).trans call.acc)
      have before := path.append group
      have stableRead : ∀ r, DataReg r → r ≠ .x5 → r ≠ .x6 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 →
          u.regs.get? r = s.regs.get? r := by
        intro r dr five six thirteen fourteen fifteen
        exact (effects.unchanged r dr five six fourteen fifteen).trans (unmodified r dr five thirteen)
      have outU := (stableRead .x12 ⟨by decide, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)).trans call.out
      have retU := (stableRead .x1 ⟨by decide, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)).trans call.ret
      have countU := (effects.unchanged .x13 ⟨by decide, by decide⟩ (by decide) (by decide) (by decide) (by decide)).trans read.count
      have length : (pre ++ groupEvents).length ≤ 12 := by rw [List.length_append]; omega
      have trace : accesses (pre ++ groupEvents) = prefixAccesses source index 1 := by
        rw [accesses_append, data, groupTrace, List.append_nil]
      have fetched : fetches (pre ++ groupEvents) =
          fetchTrace base ([6, 7, 8, 9, 10] ++ payloadSites byte) := by
        rw [fetches_append, code, groupCode, fetchTrace_append]
      by_cases terminal : byte.toNat < 128
      · have finPc : atPC base 28 u := by simpa only [if_pos terminal] using effects.pc
        refine ⟨_, u, before, ?_, by omega, ?_, ?_⟩
        · simp only [stagedLoop, if_pos terminal]
          exact ⟨finPc, outU, retU, effects.acc, countU⟩
        · simp only [reads, if_pos terminal]
          exact trace
        · simpa only [loopSites, if_pos terminal, List.append_nil] using fetched
      · let nextAcc := addGroup byte index acc
        have nextPc : atPC base 6 u := by simpa only [if_neg terminal] using effects.pc
        have srcU := (stableRead .x10 ⟨by decide, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)).trans call.srcReg
        have stageU := (stableRead .x11 ⟨by decide, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)).trans call.staged
        have tenU := (stableRead .x16 ⟨by decide, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)).trans call.ten
        have origU := (stableRead .x17 ⟨by decide, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)).trans call.origReg
        have exactNext : index + 1 + rest.length = bound := by
          have same := call.exactExtent
          simp at same
          omega
        have bytesNext : ∀ j : Fin rest.length,
            (p.view u).byteAt (source + BitVec.ofNat 64 (index + 1 + j.val)) = rest[j].toBitVec := by
          intro j
          rw [view_eq (p := p) before.memory, show index + 1 + j.val = index + (j.val + 1) by omega]
          exact call.bytes ⟨j.val + 1, by simp⟩
        have next : LoopInput p u base source output stop bound (index + 1) original nextAcc rest :=
          ⟨nextPc, srcU, stageU, outU, countU, effects.shift, effects.acc, tenU, origU, retU,
            bytesNext, exactNext, call.fit, call.originalFit, call.beforeOriginal⟩
        obtain ⟨tail, final, later, finish, tailLen, tailTrace, tailCode⟩ := ih (index + 1) nextAcc rest u
          (ctx.after before) next (by omega)
        refine ⟨(pre ++ groupEvents) ++ tail, final, before.append later, ?_, ?_, ?_, ?_⟩
        · simp only [stagedLoop, if_neg terminal]
          rw [show original - index - 1 = original - (index + 1) by omega]
          exact finish
        · rw [List.length_append]
          omega
        · rw [accesses_append, trace, tailTrace]
          simp only [reads, if_neg terminal]
          rw [Nat.add_comm 1 (reads slots rest)]
          rfl
        · rw [fetches_append, fetched, tailCode, loopSites, if_neg terminal]
          simp only [fetchTrace_append]

end Libp2p.VarintGet.RISCV64
