import Proofs.KeyProtoARM64Loop
import Requirements.KeyProtoARM64Equal

namespace Libp2p.KeyProto.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (ambient compare_carry)
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

def headerSites (_q : Request) : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]

def callSites (q : Request) := headerSites q ++ loopSites q.count

def header (s : State) (q : Request) : Memory :=
  let p := (s.readReg64 .x2)
  let m := writeHeader Memory.write8 p (prefixBytes q) s.mem
  m.write64 p (BitVec.ofNat 64 q.total)

theorem setup {b : Word} {s : State} {q : Request} (entry : CallBoundary b s q) :
    Located b s (headerSites q) ∧ Invariant b s q (roll s (headerSites q)) 0 ∧
    (roll s (headerSites q)).mem = header s q ∧
    observePath s (headerSites q) = headerTrace b (s.readReg64 .x0) (s.readReg64 .x2) q := by
  have init : Ready b s s.mem := ⟨entry.code, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  have a8 : Contains (s.readReg64 .x2) 48 ((s.readReg64 .x2) + 8#64) := ⟨8,rfl⟩
  have step1 := init.byte entry a8 8#8
  have grant1 := entry.write _ a8
  have a9 : Contains (s.readReg64 .x2) 48 ((s.readReg64 .x2) + 9#64) := ⟨9,rfl⟩
  have step2 := step1.byte entry a9 (BitVec.ofNat 8 q.kind)
  have grant2 := entry.write _ a9
  have a10 : Contains (s.readReg64 .x2) 48 ((s.readReg64 .x2) + 10#64) := ⟨10,rfl⟩
  have step3 := step2.byte entry a10 18#8
  have grant3 := entry.write _ a10
  have a11 : Contains (s.readReg64 .x2) 48 ((s.readReg64 .x2) + 11#64) := ⟨11,rfl⟩
  have step4 := step3.byte entry a11 (BitVec.ofNat 8 q.count)
  have grant4 := entry.write _ a11
  have h0 : s.mem.canRead (s.readReg64 .x0 + 8#64) 8 = true := entry.readOffset
  have h1 : s.mem.read64 (s.readReg64 .x0 + 8#64) = BitVec.ofNat 64 q.offset := entry.offsetWord
  have low (n : Nat) : (BitVec.ofNat 64 n).truncate 8 = BitVec.ofNat 8 n := by
    simp [BitVec.truncate_eq_setWidth]
  have kind := kind_eq entry.valid
  have finish := step4.size entry (BitVec.ofNat 64 q.count + 4#64)
  have size : BitVec.ofNat 64 q.total = BitVec.ofNat 64 q.count + 4#64 := by
    simp [Request.total, Request.width, Request.length, BitVec.ofNat_add]
  have ptr : dest (s.readReg64 .x2) q = (s.readReg64 .x2) + 12#64 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals try apply Invariant.mk
  all_goals
    simp [headerSites, headerTrace, Located, roll, instructions, header, prefixBytes, writeHeader,
      entry.readCount, entry.countWord, h0, h1, size, ptr, source, displacement, low, kind,
      grant1, grant2, grant3, grant4, entry.writeCount, finish.code,
      step1.code, step2.code, step3.code, step4.code, BitVec.add_assoc,
      observePath, stepEffect, load, write, accesses, permitted, evalAddrMode, MemWidth.bytes,
      entry.start, entry.running, entry.code, step1.grants, step2.grants, step3.grants,
      step4.grants]
  all_goals repeat' first | apply And.intro | exact finish | exact finish.code | exact step1.code | exact step2.code | exact step3.code | exact step4.code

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

theorem call_size (q : Request) : (callSites q).length ≤ 6 * q.count + 18 := by
  have loop (n : Nat) : (loopSites n).length = 6*n+4 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [loopSites, List.length_append, ih]; change 6 + _ = _; omega
  unfold callSites headerSites
  simp only [List.length_append, loop, List.length_cons, List.length_nil] <;> omega

end Libp2p.KeyProto.ARM64
