import Proofs.ZeroX86_64Loop

namespace Libp2p.Zero.X86_64

open X86

def width (wide : Bool) : Nat := if wide then 8 else 1

def loopSite (wide : Bool) : Site := if wide then 12 else 18

def exitTarget (wide : Bool) : Site := if wide then 18 else 24

def iteration (wide : Bool) : List Site :=
  if wide then [12, 13, 14, 15, 16, 17] else [18, 19, 20, 21, 22, 23]

def storeZero (wide : Bool) (m : Mem) (dst : Val) : Mem :=
  if wide then m.writeSize .q dst 0#64 else m.write dst 0#8

def storeMany (wide : Bool) : Nat → Mem → Val → Mem
  | 0, m, _ => m
  | n + 1, m, dst => storeMany wide n (storeZero wide m dst) (dst + BitVec.ofNat 64 (width wide))

def CanStore (wide : Bool) (base dst : Val) (n : Nat) : Prop :=
  ∀ i, i < n → Separated base (dst + BitVec.ofNat 64 (width wide * i)) (width wide)

theorem pass {wide : Bool} {base : Val} {s : Cpu}
    (image : ImageLoaded base s.mem) (live : s.ms = none)
    (entry : s.rip = sitePC base (loopSite wide)) (enough : width wide ≤ s.regs.r8.toNat)
    (zero : s.regs.rax = 0#64) (exitValid : canonical (sitePC base (exitTarget wide)) = true)
    (loopValid : canonical (sitePC base (loopSite wide)) = true)
    (apart : Separated base s.regs.rsi (width wide)) :
    ∃ t, Run base (iteration wide) s t ∧ t.rip = sitePC base (loopSite wide) ∧
      t.ms = none ∧ t.mem = storeZero wide s.mem s.regs.rsi ∧ ImageLoaded base t.mem ∧
      t.regs = { s.regs with rsi := s.regs.rsi + BitVec.ofNat 64 (width wide), r8 := s.regs.r8 - BitVec.ofNat 64 (width wide) } := by
  cases wide
  · exact bytePass image live entry enough zero exitValid loopValid apart
  · exact wordPass image live entry enough zero exitValid loopValid apart

theorem repeatPass {wide : Bool} {base : Val} {s : Cpu} (n : Nat)
    (image : ImageLoaded base s.mem) (live : s.ms = none)
    (entry : s.rip = sitePC base (loopSite wide)) (enough : width wide * n ≤ s.regs.r8.toNat)
    (zero : s.regs.rax = 0#64) (exitValid : canonical (sitePC base (exitTarget wide)) = true)
    (loopValid : canonical (sitePC base (loopSite wide)) = true)
    (allowed : CanStore wide base s.regs.rsi n) :
    ∃ t, Run base ((List.replicate n (iteration wide)).flatten) s t ∧
      t.rip = sitePC base (loopSite wide) ∧ t.ms = none ∧
      t.mem = storeMany wide n s.mem s.regs.rsi ∧ ImageLoaded base t.mem ∧
      t.regs = { s.regs with rsi := s.regs.rsi + BitVec.ofNat 64 (width wide * n), r8 := s.regs.r8 - BitVec.ofNat 64 (width wide * n) } := by
  induction n generalizing s with
  | zero =>
    exact ⟨s, .refl s, entry, live, rfl, image, by cases s.regs <;> simp⟩
  | succ n ih =>
    have first := allowed 0 (by omega)
    simp only [Nat.mul_zero, BitVec.add_zero] at first
    have oneEnough : width wide ≤ s.regs.r8.toNat := by
      rw [Nat.mul_succ] at enough
      omega
    obtain ⟨u, one, pc, running, mem, loaded, regs⟩ :=
      pass image live entry oneEnough zero exitValid loopValid first
    have dst : u.regs.rsi = s.regs.rsi + BitVec.ofNat 64 (width wide) :=
      congrArg Regs.rsi regs
    have left : u.regs.r8.toNat = s.regs.r8.toNat - width wide := by
      rw [regs]
      change (s.regs.r8 - BitVec.ofNat 64 (width wide)).toNat = _
      have value : (BitVec.ofNat 64 (width wide)).toNat = width wide := by cases wide <;> rfl
      exact (Libp2p.Copy.subtraction_nat _ _ (value.symm ▸ oneEnough)).trans (by rw [value])
    have less : width wide * n ≤ u.regs.r8.toNat := by
      rw [left]
      rw [Nat.mul_succ] at enough
      omega
    have next : CanStore wide base u.regs.rsi n := by
      intro i small
      rw [dst, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm (width wide), ← Nat.mul_succ]
      exact allowed (i + 1) (by omega)
    obtain ⟨t, rest, atLoop, alive, finalMem, resident, finalRegs⟩ :=
      ih loaded running pc less ((congrArg Regs.rax regs).trans zero) next
    refine ⟨t, one.trans rest, atLoop, alive, ?_, resident, ?_⟩
    · rw [finalMem, mem, dst]
      rfl
    · rw [finalRegs, regs]
      have same : ∀ a b x : Val, a - b - x = a - (x + b) := by
        intro a b x
        rw [BitVec.sub_sub, BitVec.add_comm b]
      simp only [same, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ,
        Nat.add_comm (width wide)]

end Libp2p.Zero.X86_64
