import Proofs.MsProtoPutARM64Loop
import Requirements.MsProtoPutARM64Equal

namespace Libp2p.MsProtoPut.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (ambient compare_carry)
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

def headerSites (q : Request) : List Nat :=
  [0,1,2,3,4,5,6,7] ++ (if q.short then [] else [8,9,10,11]) ++ [12,13,14]

def callSites (q : Request) := headerSites q ++ loopSites q.count

def header (s : State) (q : Request) : Memory :=
  let p := s.readReg64 .x2
  let a := s.mem.write8 (p + 8) (BitVec.ofNat 8 q.length)
  let b := if q.short then a else a.write8 (p + 9) 1
  b.write64 p (BitVec.ofNat 64 q.total)

theorem setup {b : Word} {s : State} {q : Request} (entry : CallBoundary b s q) :
    Located b s (headerSites q) ∧ Invariant b s q (roll s (headerSites q)) 0 ∧
    (roll s (headerSites q)).mem = header s q ∧
    observePath s (headerSites q) = headerTrace b (s.readReg64 .x0) (s.readReg64 .x2) q := by
  have init : Ready b s s.mem := ⟨entry.code, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  have a8 : Contains (s.readReg64 .x2) 144 (s.readReg64 .x2 + 8#64) := ⟨8,rfl⟩
  have a9 : Contains (s.readReg64 .x2) 144 (s.readReg64 .x2 + 9#64) := ⟨9,rfl⟩
  have step1 := init.byte entry a8 (BitVec.ofNat 8 q.length)
  have step2 := step1.byte entry a9 1
  have grant1 := entry.write _ a8
  have grant2 := entry.write _ a9
  have h0 : s.mem.canRead (s.readReg64 .x0 + 8#64) 8 = true := entry.readOffset
  have h1 : s.mem.read64 (s.readReg64 .x0 + 8#64) = BitVec.ofNat 64 q.offset := entry.offsetWord
  have carry : (VarintLength.ARM64.compareFlags (BitVec.ofNat 64 q.length) 128#64).c =
      decide (¬q.short) := by
    rw [compare_carry]
    exact Bool.eq_iff_iff.mpr (by
      rw [decide_eq_true_eq, decide_eq_true_eq, ← short_test entry.valid, Nat.not_lt]
      rfl)
  have lo : (BitVec.ofNat 64 q.length).truncate 8 = BitVec.ofNat 8 q.length := by
    simp [BitVec.truncate, BitVec.setWidth_ofNat_of_le]
  by_cases h : q.short
  · have finish := step1.size entry (BitVec.ofNat 64 q.length + 1#64)
    have size : BitVec.ofNat 64 q.total = BitVec.ofNat 64 q.length + 1#64 := total_short h
    have ptr : dest (s.readReg64 .x2) q = s.readReg64 .x2 + 9#64 := by
      simp [dest, Request.width, h]
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals try apply Invariant.mk
    all_goals
      simp [headerSites, headerTrace, Located, roll, observePath, stepEffect, load, write,
        instructions, accesses, permitted, evalAddrMode, MemWidth.bytes, header, length_word,
        h, entry.start, entry.running, entry.code, entry.readCount, entry.countWord, h0,h1,
        grant1, step1.grants, step1.code, lo, flags_adv, carry, size, entry.writeCount,
        ptr, source, displacement, finish, BitVec.add_assoc]
    all_goals repeat' first | apply And.intro | exact finish | exact finish.code | exact step1.code
  · have finish := step2.size entry (BitVec.ofNat 64 q.length + 2#64)
    have size : BitVec.ofNat 64 q.total = BitVec.ofNat 64 q.length + 2#64 := total_long h
    have ptr : dest (s.readReg64 .x2) q = s.readReg64 .x2 + 10#64 := by
      simp [dest, Request.width, h]
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals try apply Invariant.mk
    all_goals
      simp [headerSites, headerTrace, Located, roll, observePath, stepEffect, load, write,
        instructions, accesses, permitted, evalAddrMode, MemWidth.bytes, header, length_word,
        h, entry.start, entry.running, entry.code, entry.readCount, entry.countWord, h0,h1,
        grant1, grant2, step1.grants, step1.code, step2.grants, step2.code, lo, flags_adv,
        carry, size, entry.writeCount, ptr, source, displacement, finish, BitVec.add_assoc]
    all_goals repeat' first | apply And.intro | exact finish | exact finish.code | exact step1.code | exact (step2.grants _ _).trans entry.writeCount | exact step2.code

theorem call_execution {b : Word} {s : State} {q : Request} (entry : CallBoundary b s q) :
    let path := callSites q
    let f := roll s path
    Located b s path ∧ f.pc = s.readReg64 .lr ∧ f.readReg64 .x0 = 0#64 ∧
    f.mem = expected s q ∧ Ready b s f.mem ∧ observePath s path = events b s q := by
  obtain ⟨pre, inv, mem, trace⟩ := setup entry
  obtain ⟨tail, pc, result, ready, finish, obs⟩ := copyBody entry inv (Nat.zero_add _)
  dsimp only [callSites, events]
  rw [roll_append, observe_append, trace, obs]
  refine ⟨pre.append tail, pc, result, ?_, ready, rfl⟩
  rw [finish, mem, expected, ← layout_eq _ _ _ entry.valid]
  rfl

theorem call_size (q : Request) : (callSites q).length ≤ 6 * q.count + 21 := by
  have loop (n : Nat) : (loopSites n).length = 6*n+6 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [loopSites, List.length_append, ih]; change 6 + _ = _; omega
  unfold callSites headerSites
  split <;> simp only [List.length_append, loop, List.length_cons, List.length_nil] <;> omega

end Libp2p.MsProtoPut.ARM64
