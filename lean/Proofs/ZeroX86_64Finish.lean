import Proofs.ZeroX86_64Exit
import Proofs.ZeroX86_64Trace

namespace Libp2p.Zero.X86_64

open X86

def loopSites (wide : Bool) (count : Nat) : List Site :=
  let words := if wide then count / 8 else 0
  (List.replicate words (iteration true)).flatten ++
    (if wide then [12, 13] else []) ++
    (List.replicate (count - words * 8) (iteration false)).flatten ++ [18, 19]

def loopData (wide : Bool) (count : Nat) (dst : Val) : List Access :=
  let words := if wide then count / 8 else 0
  ((List.range words).map fun i => (true, dst + BitVec.ofNat 64 (8 * i), 8)) ++
    ((List.range (count - words * 8)).map fun i =>
      (true, (dst + BitVec.ofNat 64 (8 * words)) + BitVec.ofNat 64 i, 1))

theorem finishBytes {base : Val} {s : Cpu} (image : ImageLoaded base s.mem)
    (live : s.ms = none) (entry : s.rip = sitePC base 18) (zero : s.regs.rax = 0#64)
    (all : ∀ i, canonical (sitePC base i) = true)
    (allowed : CanStore false base s.regs.rsi s.regs.r8.toNat) :
    ∃ t, Run base (loopSites false s.regs.r8.toNat) s t ∧
      dataLog (loopSites false s.regs.r8.toNat) s = loopData false s.regs.r8.toNat s.regs.rsi ∧ t.rip = sitePC base 24 ∧
      t.ms = none ∧ t.mem = storeMany false s.regs.r8.toNat s.mem s.regs.rsi ∧
      ImageLoaded base t.mem ∧ t.regs.rsp = s.regs.rsp ∧ t.regs.rax = 0#64 := by
  let n := s.regs.r8.toNat
  obtain ⟨u, passes, atLoop, running, memory, loaded, regs⟩ :=
    repeatPass (wide := false) n image live entry (by simp [width, n]) zero (all 24) (all 18) allowed
  have empty : u.regs.r8 = 0#64 := by
    rw [regs]
    change s.regs.r8 - BitVec.ofNat 64 (width false * n) = _
    simp [width, n, BitVec.ofNat_toNat]
  obtain ⟨stop, pc, afterRegs, afterMem, intact⟩ := byteBranch loaded running atLoop (all 24)
  simp only [empty, if_true] at pc
  refine ⟨_, passes.trans stop, ?_, pc, intact, afterMem.trans memory, afterMem ▸ loaded, ?_, ?_⟩
  · change dataLog ((List.replicate n (iteration false)).flatten ++ [18, 19]) s = _
    rw [passes.dataAppend, repeatData n passes image (all 24) (by simp [width, n]) zero (all 18) allowed]
    have noAccess : dataLog [18, 19] u = [] := rfl
    rw [noAccess]
    simp [loopData, width, n]
  · rw [afterRegs, regs]
  · rw [afterRegs, regs]
    exact zero

theorem finishWords {base : Val} {s : Cpu} (image : ImageLoaded base s.mem)
    (live : s.ms = none) (entry : s.rip = sitePC base 12) (zero : s.regs.rax = 0#64)
    (all : ∀ i, canonical (sitePC base i) = true)
    (allowed : CanStore true base s.regs.rsi (s.regs.r8.toNat / 8))
    (tail : CanStore false base (s.regs.rsi + BitVec.ofNat 64 (8 * (s.regs.r8.toNat / 8)))
      (s.regs.r8.toNat - s.regs.r8.toNat / 8 * 8)) :
    let n := s.regs.r8.toNat
    let words := n / 8
    ∃ t, Run base (loopSites true n) s t ∧
      dataLog (loopSites true n) s = loopData true n s.regs.rsi ∧ t.rip = sitePC base 24 ∧ t.ms = none ∧
      t.mem = storeMany false (n - words * 8) (storeMany true words s.mem s.regs.rsi)
        (s.regs.rsi + BitVec.ofNat 64 (8 * words)) ∧
      ImageLoaded base t.mem ∧ t.regs.rsp = s.regs.rsp ∧ t.regs.rax = 0#64 := by
  let n := s.regs.r8.toNat
  let words := n / 8
  have enough : 8 * words ≤ n := by dsimp [words]; omega
  obtain ⟨u, passes, atLoop, running, memory, loaded, regs⟩ :=
    repeatPass (wide := true) words image live entry enough zero (all 18) (all 12) allowed
  have value : (BitVec.ofNat 64 (8 * words)).toNat = 8 * words := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    have limit := s.regs.r8.isLt
    change n < 2^64 at limit
    omega
  have left : u.regs.r8.toNat = n - words * 8 := by
    rw [regs]
    change (s.regs.r8 - BitVec.ofNat 64 (8 * words)).toNat = _
    rw [Libp2p.Copy.subtraction_nat _ _ (value.symm ▸ enough), value, Nat.mul_comm 8]
  have short : u.regs.r8.toNat < 8 := by rw [left]; dsimp [words]; omega
  let v := step instructions[13]! (step instructions[12]! u)
  obtain ⟨exit, atBytes, vRegs, vMem, vLive⟩ := compareBranch .word loaded running atLoop (all 18)
  change v.rip = sitePC base (if decide (u.regs.r8.toNat < 8) then 18 else 14) at atBytes
  simp only [short, decide_true, if_true] at atBytes
  change v.regs = u.regs at vRegs
  change v.mem = u.mem at vMem
  have count : v.regs.r8.toNat = n - words * 8 := by rw [vRegs, left]
  have address : v.regs.rsi = s.regs.rsi + BitVec.ofNat 64 (8 * words) := by rw [vRegs, regs]; rfl
  have remaining : CanStore false base v.regs.rsi v.regs.r8.toNat := by rwa [address, count]
  have stillZero : v.regs.rax = 0#64 := by rw [vRegs, regs]; exact zero
  obtain ⟨t, rest, restData, pc, alive, finalMem, finalImage, stack, code⟩ :=
    finishBytes (s := v) (vMem ▸ loaded) vLive atBytes stillZero all remaining
  refine ⟨t, ?_, ?_, pc, alive, ?_, finalImage, ?_, code⟩
  · rw [count] at rest
    simpa only [loopSites, if_true, Bool.false_eq_true,
      if_false, Nat.zero_mul, Nat.sub_zero, List.replicate_zero, List.flatten_nil,
      List.nil_append, List.append_assoc] using passes.trans (exit.trans rest)
  · have sites : loopSites true n = (List.replicate words (iteration true)).flatten ++
        ([12, 13] ++ loopSites false (n - words * 8)) := by
      simp [loopSites, words, List.append_assoc]
    change dataLog (loopSites true n) s = _
    change Run base [12, 13] u v at exit
    rw [sites, passes.dataAppend, exit.dataAppend, repeatData words passes image (all 18) enough zero (all 12) allowed]
    have noAccess : dataLog [12, 13] u = [] := rfl
    rw [noAccess, ← count, restData, count, address]
    simp [loopData, words, width, n]
  · rw [finalMem, count, address, vMem, memory]
  · rw [stack, vRegs, regs]

end Libp2p.Zero.X86_64
