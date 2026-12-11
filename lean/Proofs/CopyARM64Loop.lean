import Proofs.CopyARM64Trace

namespace Libp2p.Copy.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (write8_allPerm)

def passWidth (wide : Bool) : Nat := if wide then 8 else 1

def passSite (wide : Bool) : Site := if wide then 29 else 35

def passMemory (wide : Bool) (m : Arm64.Memory) (source destination : Word) : Arm64.Memory :=
  if wide then m.write64 destination (m.read64 source)
  else m.write8 destination (m.read8 source)

def passEvents (wide : Bool) (base source destination : Word) : List Event :=
  if wide then
    [(sitePC base 29, []), (sitePC base 30, []), (sitePC base 31, [⟨source, 8, false⟩]),
     (sitePC base 32, [⟨destination, 8, true⟩]), (sitePC base 33, []), (sitePC base 34, [])]
  else
    [(sitePC base 35, []), (sitePC base 36, [⟨source, 1, false⟩]),
     (sitePC base 37, [⟨destination, 1, true⟩]), (sitePC base 38, []), (sitePC base 39, [])]

def passesMemory (wide : Bool) : Nat → Arm64.Memory → Word → Word → Arm64.Memory
  | 0, m, _, _ => m
  | n + 1, m, source, destination =>
      let width := BitVec.ofNat 64 (passWidth wide)
      passesMemory wide n (passMemory wide m source destination) (source + width) (destination + width)

def passesEvents (wide : Bool) (base : Word) : Nat → Word → Word → List Event
  | 0, _, _ => []
  | n + 1, source, destination =>
      let width := BitVec.ofNat 64 (passWidth wide)
      passEvents wide base source destination ++ passesEvents wide base n (source + width) (destination + width)

def CanPass (wide : Bool) (base source destination : Word) (m : Arm64.Memory) : Nat → Prop
  | 0 => True
  | n + 1 =>
      let width := passWidth wide
      m.canRead source width = true ∧ m.canWrite destination width = true ∧
      Separated base destination width ∧
      CanPass wide base (source + BitVec.ofNat 64 width) (destination + BitVec.ofNat 64 width)
        (passMemory wide m source destination) n

theorem pass {wide : Bool} {base : Word} {s : State}
    (image : ImageLoaded base s.mem) (live : s.status = .Running)
    (entry : s.pc = sitePC base (passSite wide))
    (more : passWidth wide ≤ (s.readReg64 .x3).toNat)
    (canRead : s.mem.canRead (s.readReg64 .x1) (passWidth wide) = true)
    (canWrite : s.mem.canWrite (s.readReg64 .x2) (passWidth wide) = true)
    (separate : Separated base (s.readReg64 .x2) (passWidth wide)) :
    ∃ final, Observed base (passEvents wide base (s.readReg64 .x1) (s.readReg64 .x2)) s final ∧
      final.pc = sitePC base (passSite wide) ∧ final.status = .Running ∧ ImageLoaded base final.mem ∧
      final.mem = passMemory wide s.mem (s.readReg64 .x1) (s.readReg64 .x2) ∧
      final.readReg64 .x1 = s.readReg64 .x1 + BitVec.ofNat 64 (passWidth wide) ∧
      final.readReg64 .x2 = s.readReg64 .x2 + BitVec.ofNat 64 (passWidth wide) ∧
      (final.readReg64 .x3).toNat = (s.readReg64 .x3).toNat - passWidth wide := by
  have below (w : Word) (n : Nat) (fit : n < 2 ^ 64) (enough : n ≤ w.toNat) :
      (w - BitVec.ofNat 64 n).toNat = w.toNat - n := by
    have canonical : (BitVec.ofNat 64 n).toNat = n := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
    have le : (BitVec.ofNat 64 n).toNat ≤ w.toNat := by rwa [canonical]
    rw [subtraction_nat _ _ le, canonical]
  cases wide
  · change 1 ≤ (s.readReg64 .x3).toNat at more
    have nonzero : s.readReg64 .x3 ≠ 0#64 := by
      intro zero
      have eq : (s.readReg64 .x3).toNat = 0 := congrArg BitVec.toNat zero
      omega
    obtain ⟨final, trace, pc, live, resident, mem, src, dst, left⟩ :=
      byteLoopIteration image live entry nonzero canRead canWrite separate
    exact ⟨final, trace, pc, live, resident, mem, src, dst, by rw [left]; exact below _ 1 (by decide) more⟩
  · obtain ⟨final, trace, pc, live, resident, mem, src, dst, left⟩ :=
      wordLoopIteration image live entry more canRead canWrite separate
    exact ⟨final, trace, pc, live, resident, mem, src, dst, by rw [left]; exact below _ 8 (by decide) more⟩

theorem runPasses {wide : Bool} {base : Word} {s : State} (n : Nat)
    (image : ImageLoaded base s.mem) (live : s.status = .Running)
    (entry : s.pc = sitePC base (passSite wide))
    (more : passWidth wide * n ≤ (s.readReg64 .x3).toNat)
    (allowed : CanPass wide base (s.readReg64 .x1) (s.readReg64 .x2) s.mem n) :
    ∃ final, Observed base (passesEvents wide base n (s.readReg64 .x1) (s.readReg64 .x2)) s final ∧
      final.pc = sitePC base (passSite wide) ∧ final.status = .Running ∧ ImageLoaded base final.mem ∧
      final.mem = passesMemory wide n s.mem (s.readReg64 .x1) (s.readReg64 .x2) ∧
      final.readReg64 .x1 = s.readReg64 .x1 + BitVec.ofNat 64 (passWidth wide * n) ∧
      final.readReg64 .x2 = s.readReg64 .x2 + BitVec.ofNat 64 (passWidth wide * n) ∧
      (final.readReg64 .x3).toNat = (s.readReg64 .x3).toNat - passWidth wide * n := by
  induction n generalizing s with
  | zero => exact ⟨s, .done s, entry, live, image, rfl, by simp, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨canRead, canWrite, separate, later⟩ := allowed
    have nonempty : passWidth wide ≤ (s.readReg64 .x3).toNat := by
      rw [Nat.mul_succ] at more
      omega
    obtain ⟨next, first, pc, running, resident, mem, src, dst, count⟩ :=
      pass image live entry nonempty canRead canWrite separate
    have remaining : passWidth wide * n ≤ (next.readReg64 .x3).toNat := by
      rw [count]
      rw [Nat.mul_succ] at more
      omega
    have grants : CanPass wide base (next.readReg64 .x1) (next.readReg64 .x2) next.mem n := by
      rwa [src, dst, mem]
    obtain ⟨final, rest, back, done, finalImage, finalMem, finalSrc, finalDst, finalCount⟩ :=
      ih resident running pc remaining grants
    rw [src, dst] at rest
    refine ⟨final, first.trans rest, back, done, finalImage, ?_, ?_, ?_, ?_⟩
    · rw [finalMem, mem, src, dst]; rfl
    · rw [finalSrc, src, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm (passWidth wide), Nat.mul_succ]
    · rw [finalDst, dst, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm (passWidth wide), Nat.mul_succ]
    · rw [finalCount, count, Nat.mul_succ]
      omega

private theorem write8_keeps_read (m : Arm64.Memory) (p q : Word) (b : BitVec 8)
    (n : Nat) (grant : m.canRead q n = true) : (m.write8 p b).canRead q n = true := by
  have noLazy (a : Word) (h : m.isLazyFree a = false) :
      (m.write8 p b).isLazyFree a = false := by
    by_cases eq : a = p
    · subst a
      simp [Memory.isLazyFree, Memory.write8, Memory.rawPerm]
      cases m.cells p with
      | none => rfl
      | some cell =>
        obtain ⟨permission, _⟩ := cell
        cases permission <;> rfl
    · simpa [Memory.isLazyFree, Memory.write8, eq] using h
  have lazy : (m.write8 p b).allNoLazyFree q n = true := by
    have before := (Bool.and_eq_true_iff.mp grant).2
    clear grant
    induction n generalizing q with
    | zero => rfl
    | succ n ih =>
      simp only [Memory.allNoLazyFree, Bool.and_eq_true, Bool.not_eq_true'] at before ⊢
      exact ⟨noLazy q before.1, ih _ before.2⟩
  exact Bool.and_eq_true_iff.mpr ⟨by
    rw [write8_allPerm]
    exact (Bool.and_eq_true_iff.mp grant).1, lazy⟩

private theorem pass_keeps_read (wide : Bool) (m : Arm64.Memory)
    (src dst a : Word) (n : Nat) (grant : m.canRead a n = true) :
    (passMemory wide m src dst).canRead a n = true := by
  cases wide
  · exact write8_keeps_read _ _ _ _ _ grant
  · change (m.write64 dst (m.read64 src)).canRead a n = true
    unfold Memory.write64
    repeat apply write8_keeps_read
    exact grant

private theorem pass_write_perm (wide : Bool) (m : Arm64.Memory)
    (src dst a : Word) (n : Nat) :
    (passMemory wide m src dst).canWrite a n = m.canWrite a n := by
  cases wide <;> simp only [passMemory, Bool.false_eq_true, if_false, if_true,
    Memory.canWrite, Memory.write64, write8_allPerm]

theorem allowPasses (wide : Bool) (base source destination : Word) (m : Arm64.Memory) (n : Nat)
    (rights : ∀ i < n,
      let width := passWidth wide
      let offset := BitVec.ofNat 64 (width * i)
      m.canRead (source + offset) width = true ∧
      m.canWrite (destination + offset) width = true ∧
      Separated base (destination + offset) width) :
    CanPass wide base source destination m n := by
  induction n generalizing source destination m with
  | zero => trivial
  | succ n ih =>
    have first := rights 0 (by omega)
    simp only [Nat.mul_zero, BitVec.add_zero] at first
    refine ⟨first.1, first.2.1, first.2.2, ih _ _ _ ?_⟩
    intro i inside
    dsimp only
    rw [pass_write_perm]
    have shift (a : Word) :
        a + BitVec.ofNat 64 (passWidth wide) + BitVec.ofNat 64 (passWidth wide * i) =
          a + BitVec.ofNat 64 (passWidth wide * (i + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ, Nat.add_comm (passWidth wide)]
    rw [shift, shift]
    obtain ⟨read, write, apart⟩ := rights (i + 1) (by omega)
    exact ⟨pass_keeps_read _ _ _ _ _ _ read, write, apart⟩

theorem passes_keep_read (wide : Bool) (n : Nat) (m : Arm64.Memory)
    (src dst address : Word) (width : Nat) (right : m.canRead address width = true) :
    (passesMemory wide n m src dst).canRead address width = true := by
  induction n generalizing m src dst with
  | zero => exact right
  | succ n ih =>
    exact ih _ _ _ (pass_keeps_read _ _ _ _ _ _ right)

theorem passes_keep_write (wide : Bool) (n : Nat) (m : Arm64.Memory)
    (src dst address : Word) (width : Nat) :
    (passesMemory wide n m src dst).canWrite address width = m.canWrite address width := by
  induction n generalizing m src dst with
  | zero => rfl
  | succ n ih =>
    simp only [passesMemory, ih, pass_write_perm]

def mixedEvents (base src dst : Word) (count : Nat) : List Event :=
  let words := count / 8
  let offset := BitVec.ofNat 64 (8 * words)
  passesEvents true base words src dst ++ [(sitePC base 29, []), (sitePC base 30, [])] ++
    passesEvents false base (count % 8) (src + offset) (dst + offset) ++ [(sitePC base 35, [])]

def mixedMemory (m : Arm64.Memory) (src dst : Word) (count : Nat) : Arm64.Memory :=
  let words := count / 8
  let offset := BitVec.ofNat 64 (8 * words)
  passesMemory false (count % 8) (passesMemory true words m src dst) (src + offset) (dst + offset)

theorem runPayload {base : Word} {s : State}
    (image : ImageLoaded base s.mem) (live : s.status = .Running)
    (entry : s.pc = sitePC base 29)
    (wordRights : ∀ i < (s.readReg64 .x3).toNat / 8,
      let offset := BitVec.ofNat 64 (8 * i)
      s.mem.canRead (s.readReg64 .x1 + offset) 8 = true ∧
      s.mem.canWrite (s.readReg64 .x2 + offset) 8 = true ∧
      Separated base (s.readReg64 .x2 + offset) 8)
    (byteRights : ∀ i < (s.readReg64 .x3).toNat % 8,
      let offset := BitVec.ofNat 64 (8 * ((s.readReg64 .x3).toNat / 8)) + BitVec.ofNat 64 i
      s.mem.canRead (s.readReg64 .x1 + offset) 1 = true ∧
      s.mem.canWrite (s.readReg64 .x2 + offset) 1 = true ∧
      Separated base (s.readReg64 .x2 + offset) 1) :
    ∃ final, Observed base (mixedEvents base (s.readReg64 .x1) (s.readReg64 .x2)
        (s.readReg64 .x3).toNat) s final ∧
      final.pc = sitePC base 40 ∧ final.status = .Running ∧ ImageLoaded base final.mem ∧
      final.mem = mixedMemory s.mem (s.readReg64 .x1) (s.readReg64 .x2) (s.readReg64 .x3).toNat := by
  let count := (s.readReg64 .x3).toNat
  let words := count / 8
  let offset := BitVec.ofNat 64 (8 * words)
  have firstRights := allowPasses true base (s.readReg64 .x1) (s.readReg64 .x2) s.mem words wordRights
  have fit : 8 * words ≤ count := by dsimp [words]; omega
  obtain ⟨t, wordsRun, next, running, tImage, mem, src, dst, rest⟩ :=
    runPasses (wide := true) words image live entry fit firstRights
  change (t.readReg64 .x3).toNat = count - 8 * words at rest
  have remain : (t.readReg64 .x3).toNat = count % 8 := by rw [rest]; dsimp [words]; omega
  have small : (t.readReg64 .x3).toNat < 8 := by rw [remain]; omega
  let entered := (program base).evalInst instructions[30]! ((program base).evalInst instructions[29]! t)
  obtain ⟨leaveWords, byteEntry, enteredRegs, enteredMem, enteredStatus⟩ :=
    wordLoopHead tImage running next
  rw [if_pos small] at byteEntry
  have source : entered.readReg64 .x1 = s.readReg64 .x1 + offset :=
    (congrArg (·.read 1) enteredRegs).trans src
  have destination : entered.readReg64 .x2 = s.readReg64 .x2 + offset :=
    (congrArg (·.read 2) enteredRegs).trans dst
  have left : (entered.readReg64 .x3).toNat = count % 8 :=
    (congrArg (fun r : RegFile => (r.read 3).toNat) enteredRegs).trans remain
  have secondRights : CanPass false base (entered.readReg64 .x1) (entered.readReg64 .x2)
      entered.mem (count % 8) := by
    apply allowPasses
    intro i inside
    dsimp only
    rw [source, destination, show entered.mem = _ from enteredMem, mem]
    simp only [passWidth, Bool.false_eq_true, if_false, Nat.one_mul, BitVec.add_assoc]
    obtain ⟨read, write, apart⟩ := byteRights i inside
    rw [passes_keep_write]
    exact ⟨passes_keep_read _ _ _ _ _ _ _ read, write, apart⟩
  obtain ⟨u, tailRun, tailPC, tailStatus, tailImage, tailMem, _, _, empty⟩ :=
    runPasses (wide := false) (count % 8) (enteredMem ▸ tImage) (enteredStatus.trans running) byteEntry
      (by rw [left]; simp [passWidth]) secondRights
  have zero : u.readReg64 .x3 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [empty, left]
    simp [passWidth]
  obtain ⟨endLoop, stop, _, finalMem, finalStatus⟩ := byteLoopHead tailImage tailStatus tailPC
  rw [if_pos zero] at stop
  refine ⟨_, ?_, stop, finalStatus.trans tailStatus, finalMem ▸ tailImage, ?_⟩
  · rw [source, destination] at tailRun
    simpa [mixedEvents, words, count, offset, List.append_assoc] using
      wordsRun.trans (leaveWords.trans (tailRun.trans endLoop))
  · rw [finalMem, tailMem, source, destination, enteredMem, mem]
    rfl

end Libp2p.Copy.ARM64
