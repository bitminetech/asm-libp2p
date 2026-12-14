import Proofs.ShellEventARM64Loop
import Requirements.ShellEventARM64Equal

namespace Libp2p.ShellEvent.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (ambient compare_carry)
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

def startSites : List Nat := [0,1,2,3,4,5,6,7,8]
def headerSites : List Nat := [9,10,11,12,13,14]
def callSites (q : Request) :=
  startSites ++ if Fits q then headerSites ++ loopSites q.words else [22,23]

structure Checked (b : Word) (s : State) (q : Request) (t : State) : Prop where
  pc : t.pc = b + (if Fits q then 36#64 else 88#64)
  live : t.status = .Running
  mem : t.mem = s.mem
  state : t.readReg64 .x0 = s.readReg64 .x0
  cursor : t.readReg64 .x3 = BitVec.ofNat 64 q.cursor
  count : t.readReg64 .x4 = BitVec.ofNat 64 q.count
  length : t.readReg64 .x5 = BitVec.ofNat 64 q.length
  kind : t.readReg64 .x6 = q.kind
  link : t.readReg64 .lr = s.readReg64 .lr

theorem setup {b : Word} {s : State} {q : Request} (entry : CallBoundary b s q) :
    Located b s startSites ∧ Checked b s q (roll s startSites) ∧
    observePath s startSites = checkTrace b (s.readReg64 .x0) (s.readReg64 .x1) := by
  have h0 : s.mem.canRead (s.readReg64 .x0 + 8#64) 8 = true := entry.readOffset
  have h1 : s.mem.canRead (s.readReg64 .x0 + 16#64) 8 = true := entry.readCount
  have h2 : s.mem.canRead (s.readReg64 .x1 + 8#64) 8 = true := entry.readKind
  have h3 : s.mem.read64 (s.readReg64 .x0 + 8#64) = BitVec.ofNat 64 q.offset := entry.offsetWord
  have h4 : s.mem.read64 (s.readReg64 .x0 + 16#64) = BitVec.ofNat 64 q.count := entry.countWord
  have h5 : s.mem.read64 (s.readReg64 .x1 + 8#64) = q.kind := entry.kindWord
  have carry : (VarintLength.ARM64.compareFlags (BitVec.ofNat 64 q.room) (BitVec.ofNat 64 q.length)).c =
      decide (Fits q) := by
    rw [compare_carry]
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, room_test entry.valid])
  refine ⟨?_, ?_, ?_⟩
  · simp [startSites, Located, stepEffect, load, write, instructions, permitted, evalAddrMode,
      entry.start, entry.running, entry.code, entry.readExtent, entry.readSize, h0,h1,h2, BitVec.add_assoc]
  · constructor <;> by_cases ok : Fits q <;>
      simp [startSites, roll, stepEffect, load, write, entry.start, entry.running, entry.extentWord,
        entry.sizeWord, h3,h4,h5, flags_adv, carry, cursor_eq, room_eq entry.valid,
        room_test entry.valid, ok, BitVec.add_assoc]
  · simp [startSites, observePath, stepEffect, instructions, accesses, evalAddrMode, load, write,
      entry.start, checkTrace, BitVec.add_assoc]

def header (s : State) (q : Request) : Memory :=
  let p := dest (s.readReg64 .x0) q
  let m := s.mem.write64 (s.readReg64 .x0 + 16) (BitVec.ofNat 64 q.count + BitVec.ofNat 64 q.length)
  (m.write64 p (BitVec.ofNat 64 q.length)).write64 (p+8) q.kind

theorem reserve {b : Word} {s t : State} {q : Request} (entry : CallBoundary b s q)
    (ok : Fits q) (c : Checked b s q t) :
    Located b t headerSites ∧ Invariant b s q (roll t headerSites) 0 ∧
    (roll t headerSites).mem = header s q ∧
    observePath t headerSites = headerTrace b (s.readReg64 .x0) (dest (s.readReg64 .x0) q) := by
  have init : Ready b s s.mem := ⟨entry.code,fun _ => rfl⟩
  have step1 := init.store entry ok .count (BitVec.ofNat 64 q.count + BitVec.ofNat 64 q.length)
  have step2 := step1.store entry ok .size (BitVec.ofNat 64 q.length)
  have step3 := step2.store entry ok .kind q.kind
  have h1 := entry.write ok _ .count
  have h2 := entry.write ok _ .size
  have h3 := entry.write ok _ .kind
  have addr : s.readReg64 .x0 + BitVec.ofNat 64 q.cursor = dest (s.readReg64 .x0) q := rfl
  have d : displacement 0 = 16#64 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals try apply Invariant.mk
  all_goals
    simp [headerSites, Located, stepEffect, write, instructions, permitted, evalAddrMode, header,
      roll, observePath, accesses, headerTrace, c.pc, c.live, c.state, c.link, c.mem, c.length,
      c.kind, c.count, c.cursor, addr, entry.code, ok, step1.code, step2.code, step3.code,
      step1.grants, step2.grants, h1,h2,h3, d, BitVec.add_assoc]
  all_goals
    repeat' first | apply And.intro | exact step3 | exact step1.code | exact step2.code | exact step3.code | exact h1 | exact (step1.grants _).trans h2 | exact (step2.grants _).trans h3

theorem call_execution {b : Word} {s : State} {q : Request} (entry : CallBoundary b s q) :
    let path := callSites q
    let f := roll s path
    Located b s path ∧ f.pc = s.readReg64 .lr ∧ f.readReg64 .x0 = status q ∧
      f.mem = expected s q ∧ observePath s path = events b s q := by
  obtain ⟨pre, checked, first⟩ := setup entry
  dsimp only [callSites, events]
  rw [roll_append, observe_append, first]
  by_cases ok : Fits q
  · obtain ⟨head, inv, mem, trace⟩ := reserve entry ok checked
    obtain ⟨tail, pc, result, finish, obs⟩ := clear entry ok inv (Nat.zero_add _)
    rw [if_pos ok, if_pos ok, roll_append, observe_append, trace, obs, finish, mem]
    exact ⟨pre.append (head.append tail), pc, by simpa only [status, if_pos ok] using result,
      by rw [expected, appendRecord, if_pos ok, count_eq ok]; rfl, rfl⟩
  · rw [if_neg ok, if_neg ok]
    refine ⟨pre.append ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp [Located, instructions, permitted, roll, observePath, accesses, stepEffect, write,
      checked.pc, checked.mem, checked.live, checked.link, entry.code, status, expected,
      appendRecord, ok, BitVec.add_assoc]

theorem call_size (q : Request) : (callSites q).length ≤ 5 * q.words + 19 := by
  have loop (n : Nat) : (loopSites n).length = 5*n+4 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [loopSites, List.length_append, ih]; change 5 + _ = _; omega
  unfold callSites
  split <;> simp only [List.length_append, startSites, headerSites, loop, List.length_cons,
    List.length_nil] <;> omega

end Libp2p.ShellEvent.ARM64
