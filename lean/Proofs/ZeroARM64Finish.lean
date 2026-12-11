import Proofs.ZeroARM64Entry

namespace Libp2p.Zero.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (compareFlags)

def loopTrace (wide : Bool) (count : Nat) : List Site :=
  let words := if wide then count / 8 else 0
  (List.replicate words (iteration true)).flatten ++
    (if wide then [11, 12] else []) ++
    (List.replicate (count - words * 8) (iteration false)).flatten ++ [17, 22, 23]

theorem finishBytes {base : Address} {s : State} (image : ImageLoaded base s.mem)
    (live : s.status = .Running) (entry : s.pc = pcAt base 17)
    (allowed : CanStore false base (s.readReg64 .x1) s.mem (s.readReg64 .x4).toNat) :
    ∃ t, Run base ((List.replicate (s.readReg64 .x4).toNat (iteration false)).flatten ++
      [17, 22, 23]) s t ∧
      t.mem = storeMany false (s.readReg64 .x4).toNat s.mem (s.readReg64 .x1) ∧
      t.status = s.status ∧ t.pc = s.readReg64 .lr ∧ t.readReg64 .x0 = 0#64 := by
  obtain ⟨u, steps, atLoop, memory, loaded, running, link, _, count⟩ :=
    repeatPass (wide := false) (s.readReg64 .x4).toNat image live entry
      (by simp [width]) allowed
  have empty : u.readReg64 .x4 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [count]
    simp [width]
  have exit := byteExit loaded (running.trans live) atLoop empty
  have returned := returnStatus true (s := u.setPC (pcAt base 22)) loaded (running.trans live) rfl
  refine ⟨_, steps.trans (exit.trans returned), memory, running, link, rfl⟩

theorem finishWords {base : Address} {s : State}
    (image : ImageLoaded base s.mem) (live : s.status = .Running) (entry : s.pc = pcAt base 11)
    (allowed : CanStore true base (s.readReg64 .x1) s.mem ((s.readReg64 .x4).toNat / 8))
    (tail : let n := (s.readReg64 .x4).toNat
      let words := n / 8
      CanStore false base (s.readReg64 .x1 + BitVec.ofNat 64 (8 * words))
        (storeMany true words s.mem (s.readReg64 .x1)) (n - words * 8)) :
    let n := (s.readReg64 .x4).toNat
    let words := n / 8
    ∃ t, Run base (loopTrace true n) s t ∧
      t.mem = storeMany false (n - words * 8) (storeMany true words s.mem (s.readReg64 .x1))
        (s.readReg64 .x1 + BitVec.ofNat 64 (8 * words)) ∧
      t.status = s.status ∧ t.pc = s.readReg64 .lr ∧ t.readReg64 .x0 = 0#64 := by
  let n := (s.readReg64 .x4).toNat
  let words := n / 8
  have enough : width true * words ≤ n := by simp [width, words]; omega
  obtain ⟨u, steps, atLoop, memory, loaded, running, link, address, count⟩ :=
    repeatPass (wide := true) words image live entry enough allowed
  have short : (u.readReg64 .x4).toNat < 8 := by
    rw [count]
    change n - 8 * (n / 8) < 8
    omega
  let v := (u.setPState (compareFlags (u.readReg64 .x4) 8)).setPC (pcAt base 17)
  have exit : Run base [11, 12] u v := wordExit loaded (running.trans live) atLoop short
  have left : (v.readReg64 .x4).toNat = n - words * 8 := by
    change (u.readReg64 .x4).toNat = _
    rw [count]
    change n - 8 * words = n - words * 8
    rw [Nat.mul_comm 8]
  have pointer : v.readReg64 .x1 = s.readReg64 .x1 + BitVec.ofNat 64 (8 * words) := address
  have permitted : CanStore false base (v.readReg64 .x1) v.mem (v.readReg64 .x4).toNat := by
    change CanStore false base (v.readReg64 .x1) u.mem (v.readReg64 .x4).toNat
    rwa [pointer, memory, left]
  obtain ⟨t, rest, finalMem, status, pc, result⟩ :=
    finishBytes (s := v) loaded (running.trans live) rfl permitted
  rw [left] at rest
  refine ⟨t, ?_, ?_, status.trans running, pc.trans link, result⟩
  · simpa only [loopTrace, if_true, List.append_assoc] using steps.trans (exit.trans rest)
  · change t.mem = _
    rw [finalMem, left, pointer]
    change storeMany false (n - words * 8) u.mem _ = _
    rw [memory]

theorem storeMany_rights (wide : Bool) (n : Nat) (m : Arm64.Memory) (dst ptr : Address)
    (len : Nat) : (storeMany wide n m dst).canWrite ptr len = m.canWrite ptr len := by
  induction n generalizing m dst with
  | zero => rfl
  | succ n ih => rw [storeMany, ih, store_rights]

def writable (base : Address) (s : State) : Prop :=
  let j := descriptor s
  let start := s.readReg64 .x1 + j.offset
  ∀ off width, off + width ≤ j.count.toNat →
    s.mem.canWrite (start + BitVec.ofNat 64 off) width = true ∧
    Separated base (start + BitVec.ofNat 64 off) width

def callTrace (j : WordJob) : List Site :=
  setupSites j ++ if valid j then
    loopTrace (decide ((j.offset &&& 7#64) = 0#64)) j.count.toNat
  else [24, 25]

def outputMemory (s : State) : Arm64.Memory :=
  let j := descriptor s
  let start := s.readReg64 .x1 + j.offset
  let words := if (j.offset &&& 7#64) = 0#64 then j.count.toNat / 8 else 0
  if valid j then
    storeMany false (j.count.toNat - 8 * words) (storeMany true words s.mem start)
      (start + BitVec.ofNat 64 (8 * words))
  else s.mem

set_option maxHeartbeats 1500000 in
theorem call {base : Address} {s : State} (image : ImageLoaded base s.mem)
    (live : s.status = .Running) (entry : s.pc = pcAt base 0) (job : readable s)
    (state : valid (descriptor s) = true → writable base s) :
    ∃ t, Run base (callTrace (descriptor s)) s t ∧ t.pc = s.readReg64 .lr ∧
      t.mem = outputMemory s ∧ t.status = s.status ∧
      t.readReg64 .x0 = if valid (descriptor s) then 0#64 else 1#64 := by
  let j := descriptor s
  let start := s.readReg64 .x1 + j.offset
  obtain ⟨u, front, memory, status, link, choice⟩ := prepare image live entry job
  have resident : ImageLoaded base u.mem := by rwa [memory]
  have running := status.trans live
  by_cases good : valid j = true
  · have allowed := state good
    simp only [show descriptor s = j by rfl, good, if_true] at choice
    obtain ⟨pc, address, count⟩ := choice
    change u.readReg64 .x1 = start at address
    by_cases aligned : (j.offset &&& 7#64) = 0#64
    · have atWords : u.pc = pcAt base 11 := by
        simpa [aligned, loopSite] using pc
      have words : CanStore true base (u.readReg64 .x1) u.mem ((u.readReg64 .x4).toNat / 8) := by
        intro i hi
        rw [count] at hi
        dsimp only
        rw [address, memory]
        have bounded : 8 * i + 8 ≤ j.count.toNat := by omega
        exact allowed (8 * i) 8 bounded
      have tail : CanStore false base
          (u.readReg64 .x1 + BitVec.ofNat 64 (8 * ((u.readReg64 .x4).toNat / 8)))
          (storeMany true ((u.readReg64 .x4).toNat / 8) u.mem (u.readReg64 .x1))
          ((u.readReg64 .x4).toNat - (u.readReg64 .x4).toNat / 8 * 8) := by
        intro i hi
        rw [count] at hi
        dsimp only
        rw [count, address, BitVec.add_assoc, ← BitVec.ofNat_add, storeMany_rights, memory]
        have bounded : 8 * (j.count.toNat / 8) + i + 1 ≤ j.count.toNat := by omega
        simpa only [width, Bool.false_eq_true, if_false, Nat.one_mul] using allowed (8 * (j.count.toNat / 8) + i) 1 bounded
      obtain ⟨t, rest, final, alive, returned, result⟩ :=
        finishWords resident running atWords words tail
      rw [count] at rest final
      refine ⟨t, ?_, returned.trans link, ?_, alive.trans status, ?_⟩
      · simpa only [callTrace, show descriptor s = j by rfl, good, aligned, if_true,
          decide_true] using front.trans rest
      · rw [final, memory, address]
        simp only [outputMemory, show descriptor s = j by rfl, good, aligned, if_true]
        rw [Nat.mul_comm 8]
      · simpa [show descriptor s = j by rfl, good] using result
    · have atBytes : u.pc = pcAt base 17 := by
        simpa [aligned, loopSite] using pc
      have bytes : CanStore false base (u.readReg64 .x1) u.mem (u.readReg64 .x4).toNat := by
        intro i hi
        rw [count] at hi
        dsimp only
        rw [address, memory]
        have bounded : i + 1 ≤ j.count.toNat := by omega
        simpa only [width, Bool.false_eq_true, if_false, Nat.one_mul] using allowed i 1 bounded
      obtain ⟨t, rest, final, alive, returned, result⟩ := finishBytes resident running atBytes bytes
      rw [count] at rest final
      refine ⟨t, ?_, returned.trans link, ?_, alive.trans status, ?_⟩
      · simpa [callTrace, show descriptor s = j by rfl, good, aligned, loopTrace] using front.trans rest
      · simpa [outputMemory, show descriptor s = j by rfl, good, aligned, storeMany, start,
          memory, address] using final
      · simpa [show descriptor s = j by rfl, good] using result
  · have atExit : u.pc = pcAt base 24 := by
      simpa only [show descriptor s = j by rfl, good, if_false] using choice
    let t := (u.writeReg64 .x0 1#64).setPC (u.readReg64 .lr)
    have rest : Run base [24, 25] u t := returnStatus false resident running atExit
    refine ⟨t, ?_, link, ?_, status, ?_⟩
    · simpa [callTrace, show descriptor s = j by rfl, good, exitSite, returnSite] using front.trans rest
    · simpa [outputMemory, show descriptor s = j by rfl, good] using memory
    · simp [show descriptor s = j by rfl, good]
      rfl

end Libp2p.Zero.ARM64
