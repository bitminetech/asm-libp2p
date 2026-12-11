import Proofs.ZeroARM64Memory

namespace Libp2p.Zero.ARM64

open Arm64

def CanStore (wide : Bool) (base dst : Address) (memory : Arm64.Memory) (n : Nat) : Prop :=
  ∀ i, i < n →
    let address := dst + BitVec.ofNat 64 (width wide * i)
    memory.canWrite address (width wide) = true ∧ Separated base address (width wide)

theorem pass {wide : Bool} {base : Address} {s : State}
    (image : ImageLoaded base s.mem) (live : s.status = .Running)
    (entry : s.pc = pcAt base (loopSite wide)) (enough : width wide ≤ (s.readReg64 .x4).toNat)
    (grant : s.mem.canWrite (s.readReg64 .x1) (width wide) = true)
    (separate : Separated base (s.readReg64 .x1) (width wide)) :
    ∃ t, Run base (iteration wide) s t ∧ t.pc = pcAt base (loopSite wide) ∧
      t.mem = storeZero wide s.mem (s.readReg64 .x1) ∧ t.status = s.status ∧
      t.readReg64 .lr = s.readReg64 .lr ∧
      t.readReg64 .x1 = s.readReg64 .x1 + BitVec.ofNat 64 (width wide) ∧
      (t.readReg64 .x4).toNat = (s.readReg64 .x4).toNat - width wide := by
  have resident := store_image wide image separate
  have fit : (BitVec.ofNat 64 (width wide)).toNat = width wide := by cases wide <;> rfl
  have small : (BitVec.ofNat 64 (width wide)).toNat ≤ (s.readReg64 .x4).toNat := by rwa [fit]
  have count := Libp2p.Copy.subtraction_nat (s.readReg64 .x4) (BitVec.ofNat 64 (width wide)) small
  rw [fit] at count
  cases wide
  · have nonzero : s.readReg64 .x4 ≠ 0#64 := by
      intro zero
      have empty : (s.readReg64 .x4).toNat = 0 := congrArg BitVec.toNat zero
      have positive : 1 ≤ (s.readReg64 .x4).toNat := enough
      omega
    obtain ⟨t, run, pc, memory, status, link, pointer, left⟩ := bytePass image live entry nonzero grant resident
    exact ⟨t, run, pc, memory, status, link, pointer, by rw [left]; exact count⟩
  · obtain ⟨t, run, pc, memory, status, link, pointer, left⟩ := wordPass image live entry enough grant resident
    exact ⟨t, run, pc, memory, status, link, pointer, by rw [left]; exact count⟩

theorem repeatPass {wide : Bool} {base : Address} {s : State} (n : Nat)
    (image : ImageLoaded base s.mem) (live : s.status = .Running)
    (entry : s.pc = pcAt base (loopSite wide))
    (enough : width wide * n ≤ (s.readReg64 .x4).toNat)
    (allowed : CanStore wide base (s.readReg64 .x1) s.mem n) :
    ∃ t, Run base ((List.replicate n (iteration wide)).flatten) s t ∧
      t.pc = pcAt base (loopSite wide) ∧
      t.mem = storeMany wide n s.mem (s.readReg64 .x1) ∧ ImageLoaded base t.mem ∧
      t.status = s.status ∧ t.readReg64 .lr = s.readReg64 .lr ∧
      t.readReg64 .x1 = s.readReg64 .x1 + BitVec.ofNat 64 (width wide * n) ∧
      (t.readReg64 .x4).toNat = (s.readReg64 .x4).toNat - width wide * n := by
  induction n generalizing s with
  | zero =>
    exact ⟨s, .done s, entry, rfl, image, rfl, rfl, by simp, by simp⟩
  | succ n ih =>
    have first := allowed 0 (by omega)
    simp only [Nat.mul_zero, BitVec.add_zero] at first
    have oneEnough : width wide ≤ (s.readReg64 .x4).toNat := by
      rw [Nat.mul_succ] at enough
      omega
    obtain ⟨u, one, upc, memory, status, link, pointer, remaining⟩ :=
      pass image live entry oneEnough first.1 first.2
    have next : CanStore wide base (u.readReg64 .x1) u.mem n := by
      intro i small
      have off : u.readReg64 .x1 + BitVec.ofNat 64 (width wide * i) =
          s.readReg64 .x1 + BitVec.ofNat 64 (width wide * (i + 1)) := by
        rw [pointer, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ,
          Nat.add_comm (width wide)]
      dsimp only
      rw [off, memory, store_rights]
      exact allowed (i + 1) (by omega)
    have manyEnough : width wide * n ≤ (u.readReg64 .x4).toNat := by
      rw [remaining]
      rw [Nat.mul_succ] at enough
      omega
    obtain ⟨t, rest, atLoop, finalMem, loaded, running, returnWord, advanced, left⟩ :=
      ih (memory ▸ store_image wide image first.2) (status.trans live) upc manyEnough next
    refine ⟨t, one.trans rest, atLoop, ?_, loaded, running.trans status, returnWord.trans link, ?_, ?_⟩
    · rw [finalMem, memory, pointer]
      rfl
    · rw [advanced, pointer, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ,
        Nat.add_comm (width wide)]
    · rw [left, remaining, Nat.mul_succ]
      omega

end Libp2p.Zero.ARM64
