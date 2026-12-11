import Proofs.ZeroRISCV64Dispatch

namespace Libp2p.Zero.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.Copy.RISCV64 (GPR Word DataAccess)

def payloadSites (useWords : Bool) (n : Nat) : List Index :=
  let words := if useWords then n / 8 else 0
  (List.replicate words (iteration true)).flatten ++
    (if useWords then [10] else []) ++
    (List.replicate (n - words * 8) (iteration false)).flatten ++ [15]

def payloadWrites (useWords : Bool) (n : Nat) (dst : Address) : List DataAccess :=
  let words := if useWords then n / 8 else 0
  writes true words dst ++ writes false (n - words * 8) (dst + BitVec.ofNat 64 (8 * words))

def payloadMem (p : Placement) (useWords : Bool) (n : Nat) (dst : Address) (t : Machine) : Machine :=
  let words := if useWords then n / 8 else 0
  storeMany p false (n - words * 8) (dst + BitVec.ofNat 64 (8 * words)) (storeMany p true words dst t)

theorem finishBytes {p : Placement} {base dst : Address} {s t : Machine}
    {inputs : List Region} {output : Region} (frame : Frame p output s t)
    (boundary : Boundary p s base inputs output) (code : InvocationCode p base s)
    (pc : t.regs.get? .PC = some (sitePC base 15))
    {count : Word} (addr : GPR.source.get t = some dst)
    (left : GPR.sourceOffset.get t = some count)
    (writable : Writable false output dst count.toNat) :
    ∃ u, LocalAccess p base inputs output (payloadSites false count.toNat) (payloadWrites false count.toNat dst) t u ∧
      Frame p output s u ∧ u.regs.get? .PC = some (sitePC base 20) ∧
      u.mem = (payloadMem p false count.toNat dst t).mem := by
  let n := count.toNat
  obtain ⟨a, passes, frameA, pcA, memA, _, empty, _⟩ :=
    frame.repeatPass (wide := false) n boundary code pc addr left (by simp) (by simp [width, n]) writable
  have none : GPR.sourceOffset.get a = some 0 := by
    simpa [n, width, BitVec.ofNat_toNat] using empty
  obtain ⟨checked, _⟩ := frameA.branchCompareZero boundary code pcA (left := .sourceOffset)
    Branch.byteExit none
  let u := branchState base 15 20 a
  have last : LocalAt p base inputs output 15 a u := by simpa [testedState, u] using checked
  have path := passes.append ((LocalRun.single last).accessFree (quiet1 True.intro))
  refine ⟨u, ?_, frameA.branch base 15 20, read_put _ _ _, ?_⟩
  · simpa [payloadSites, payloadWrites, writes, n] using path
  · simpa [payloadMem, storeMany, n] using memA

set_option maxHeartbeats 1300000 in
theorem finishWords {p : Placement} {base dst : Address} {s t : Machine}
    {inputs : List Region} {output : Region} (frame : Frame p output s t)
    (boundary : Boundary p s base inputs output) (code : InvocationCode p base s)
    (pc : t.regs.get? .PC = some (sitePC base 10)) {count : Word}
    (addr : GPR.source.get t = some dst) (left : GPR.sourceOffset.get t = some count)
    (limit : GPR.count.get t = some 8)
    (wordRoom : Writable true output dst (count.toNat / 8))
    (byteRoom : Writable false output (dst + BitVec.ofNat 64 (8 * (count.toNat / 8)))
      (count.toNat - count.toNat / 8 * 8)) :
    ∃ u, LocalAccess p base inputs output (payloadSites true count.toNat) (payloadWrites true count.toNat dst) t u ∧
      Frame p output s u ∧ u.regs.get? .PC = some (sitePC base 20) ∧
      u.mem = (payloadMem p true count.toNat dst t).mem := by
  let n := count.toNat
  let words := n / 8
  have enough : 8 * words ≤ n := by dsimp [words]; omega
  obtain ⟨a, passes, frameA, pcA, memA, addrA, countA, limitA⟩ :=
    frame.repeatPass (wide := true) words boundary code pc addr left (fun _ => limit) enough wordRoom
  let rest := count - BitVec.ofNat 64 (8 * words)
  have widthOK : (BitVec.ofNat 64 (8 * words)).toNat = 8 * words := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    have h := count.isLt
    change n < 2^64 at h
    omega
  have remain : rest.toNat = n - words * 8 := by
    unfold rest
    rw [Libp2p.Copy.subtraction_nat _ _ (widthOK.symm ▸ enough), widthOK, Nat.mul_comm]
  have short : rest.toNat < (8#64).toNat := by
    rw [remain]
    change _ < 8
    dsimp [words]
    omega
  obtain ⟨finish, _⟩ := frameA.branchCompare boundary code pcA (left := .sourceOffset)
    (right := .count) Branch.wordExit countA (limitA.trans limit)
  let b := branchState base 10 15 a
  have last : LocalAt p base inputs output 10 a b := by
    change LocalAt p base inputs output 10 a (testedState base 10 15 (decide (rest.toNat < (8#64).toNat)) a) at finish
    simpa only [testedState, decide_eq_true_eq, if_pos short] using finish
  have addrB : GPR.source.get b = some (dst + BitVec.ofNat 64 (8 * words)) := by
    simpa [b, branchState, staged, GPR.getPC, GPR.getNext, width] using addrA
  have countB : GPR.sourceOffset.get b = some rest := by
    simpa [b, branchState, staged, GPR.getPC, GPR.getNext] using countA
  have room : Writable false output (dst + BitVec.ofNat 64 (8 * words)) rest.toNat := remain.symm ▸ byteRoom
  obtain ⟨u, bytes, frameU, pcU, memU⟩ := finishBytes (frameA.branch base 10 15)
    boundary code (read_put _ _ _) addrB countB room
  have trail := passes.append (((LocalRun.single last).accessFree (quiet1 True.intro)).append bytes)
  refine ⟨u, ?_, frameU, pcU, ?_⟩
  · simpa [payloadSites, payloadWrites, writes, remain, List.append_assoc, words, n] using trail
  · change u.mem = (storeMany p false (n - words * 8) _ (storeMany p true words dst t)).mem
    rw [memU]
    simp only [payloadMem, Bool.false_eq_true, if_false, Nat.zero_mul, Nat.mul_zero, Nat.sub_zero, BitVec.add_zero, if_true,
      storeMany, remain]
    exact storeMany_mem _ _ _ _ memA

end Libp2p.Zero.RISCV64
