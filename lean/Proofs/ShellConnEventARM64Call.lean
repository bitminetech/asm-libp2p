import Proofs.ShellConnEventARM64Memory
import Requirements.ShellConnEventARM64Equal

namespace Libp2p.ShellConnEvent.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (ambient compare_carry)
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

def startSites : List Nat := [0,1,2,3,4,5,6,7,8]
def successSites : List Nat := [9,10,11,12,13,14,15,16,17,18,19]
def callSites (q : Request) :=
  startSites ++ if Fits q then successSites else [20,21]

structure Checked (b : Word) (s : State) (q : Request) (t : State) : Prop where
  pc : t.pc = b + (if Fits q then 36#64 else 80#64)
  live : t.status = .Running
  mem : t.mem = s.mem
  state : t.readReg64 .x0 = s.readReg64 .x0
  request : t.readReg64 .x1 = s.readReg64 .x1
  cursor : t.readReg64 .x3 = BitVec.ofNat 64 q.cursor
  count : t.readReg64 .x4 = BitVec.ofNat 64 q.count
  length : t.readReg64 .x5 = BitVec.ofNat 64 q.length
  kind : t.readReg64 .x6 = q.kind
  link : t.readReg64 .lr = s.readReg64 .lr

theorem setup {b : Word} {s : State} {q : Request} (entry : CallBoundary b s q) :
    Located b s startSites ∧ Checked b s q (roll s startSites) ∧
    observePath s startSites = checkTrace b (s.readReg64 .x0) (s.readReg64 .x1) := by
  have size : 32#64 = BitVec.ofNat 64 q.length := rfl
  have h0 : s.mem.canRead (s.readReg64 .x0 + 8#64) 8 = true := entry.readOffset
  have h1 : s.mem.canRead (s.readReg64 .x0 + 16#64) 8 = true := entry.readCount
  have h3 : s.mem.read64 (s.readReg64 .x0 + 8#64) = BitVec.ofNat 64 q.offset := entry.offsetWord
  have h4 : s.mem.read64 (s.readReg64 .x0 + 16#64) = BitVec.ofNat 64 q.count := entry.countWord
  have carry : (VarintLength.ARM64.compareFlags (BitVec.ofNat 64 q.room) (BitVec.ofNat 64 q.length)).c =
      decide (Fits q) := by
    rw [compare_carry]
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, room_test entry.valid])
  refine ⟨?_, ?_, ?_⟩
  · simp [startSites, Located, stepEffect, load, write, instructions, permitted, evalAddrMode,
      entry.start, entry.running, entry.code, entry.readExtent, entry.readKind, h0,h1, BitVec.add_assoc]
  · constructor <;> by_cases ok : Fits q <;>
      simp [startSites, roll, stepEffect, load, write, entry.start, entry.running, entry.extentWord,
        entry.kindWord, h3,h4,size, flags_adv, carry, cursor_eq, room_eq entry.valid,
        room_test entry.valid, ok, BitVec.add_assoc] <;> rfl
  · simp [startSites, observePath, stepEffect, instructions, accesses, evalAddrMode, load, write,
      entry.start, checkTrace, BitVec.add_assoc]

theorem reserve {b : Word} {s t : State} {q : Request} (entry : CallBoundary b s q)
    (ok : Fits q) (c : Checked b s q t) :
    let f := roll t successSites
    Located b t successSites ∧ f.pc = s.readReg64 .lr ∧ f.readReg64 .x0 = 0#64 ∧
      f.mem = expected s q ∧
      observePath t successSites = successTrace b (s.readReg64 .x0) (s.readReg64 .x1) (dest (s.readReg64 .x0) q) := by
  have readH : s.mem.canRead ((s.readReg64 .x1) + 8#64) 8 = true := entry.readHandle
  have readV : s.mem.canRead ((s.readReg64 .x1) + 16#64) 8 = true := entry.readValue
  have handle : s.mem.read64 ((s.readReg64 .x1) + 8#64) = q.handle := entry.handleWord
  have value : s.mem.read64 ((s.readReg64 .x1) + 16#64) = q.value := entry.valueWord
  have init : Ready b s s.mem := ⟨entry.code,fun _ => rfl⟩
  have step1 := init.store entry ok .count (BitVec.ofNat 64 q.count + BitVec.ofNat 64 q.length)
  have step2 := step1.store entry ok .size (BitVec.ofNat 64 q.length)
  have step3 := step2.store entry ok .kind q.kind
  have h1 := entry.write ok _ .count
  have h2 := entry.write ok _ .size
  have h3 := entry.write ok _ .kind
  have step4 := step3.store entry ok .handle q.handle
  have step5 := step4.store entry ok .value q.value
  have addr : s.readReg64 .x0 + BitVec.ofNat 64 q.cursor = dest (s.readReg64 .x0) q := rfl
  have h4 := entry.write ok _ .handle
  have h5 := entry.write ok _ .value
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp [successSites, Located, stepEffect, load, write, instructions, permitted, evalAddrMode,
      roll, observePath, accesses, successTrace, c.pc, c.live, c.state, c.link, c.mem, c.length,
      c.kind, c.count, c.cursor, addr, entry.code, ok, c.request, handle, value, readH, readV,
      expected, appendRecord, record, count_eq ok, BitVec.add_assoc]
  exact ⟨h1, (step1.grants _).trans h2, step1.code, (step2.grants _).trans h3, step2.code,
    (step3.grants _).trans h4, step3.code, (step4.grants _).trans h5, step4.code, step5.code⟩

theorem call_execution {b : Word} {s : State} {q : Request} (entry : CallBoundary b s q) :
    let path := callSites q
    let f := roll s path
    Located b s path ∧ f.pc = s.readReg64 .lr ∧ f.readReg64 .x0 = status q ∧
      f.mem = expected s q ∧ observePath s path = events b s q := by
  obtain ⟨pre, checked, first⟩ := setup entry
  dsimp only [callSites, events]
  rw [roll_append, observe_append, first]
  by_cases ok : Fits q
  · obtain ⟨head, pc, result, mem, trace⟩ := reserve entry ok checked
    rw [if_pos ok, if_pos ok, trace]
    exact ⟨pre.append head, pc, by simpa only [status, if_pos ok] using result, mem, rfl⟩
  · rw [if_neg ok, if_neg ok]
    refine ⟨pre.append ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp [Located, instructions, permitted, roll, observePath, accesses, stepEffect, write,
      checked.pc, checked.mem, checked.live, checked.link, entry.code, status, expected,
      appendRecord, ok, BitVec.add_assoc]

theorem call_size (q : Request) : (callSites q).length ≤ 20 := by
  unfold callSites
  split <;> decide

end Libp2p.ShellConnEvent.ARM64
