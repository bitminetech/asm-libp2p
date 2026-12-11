import Models.ZeroX86_64Trace
import Proofs.ZeroX86_64Repeat

namespace Libp2p.Zero.X86_64

open X86
open Libp2p.VarintPut.X86_64 (Observation observe)

theorem Run.logAppend {base : Val} {s t : Cpu} {left : List Site} (run : Run base left s t)
    (right : List Site) : logEvents (left ++ right) s = logEvents left s ++ logEvents right t := by
  induction run with
  | refl => rfl
  | next h _ ih =>
    cases h
    simp only [List.cons_append, logEvents, ih]

theorem Run.dataAppend {base : Val} {s t : Cpu} {left : List Site} (run : Run base left s t)
    (right : List Site) : dataLog (left ++ right) s = dataLog left s ++ dataLog right t := by
  simp only [dataLog, run.logAppend, List.flatMap_append]

theorem Run.logPC {base : Val} {s t : Cpu} {sites : List Site} (run : Run base sites s t) :
    (logEvents sites s).map Observation.pc = sites.map (sitePC base) := by
  induction run with
  | refl => rfl
  | next h _ ih =>
    cases h with
    | exec pc live fetched =>
      simp only [logEvents, List.map_cons, ih]
      unfold Libp2p.VarintPut.X86_64.observe
      split <;> simp [pc]

set_option linter.unusedSimpArgs false in
theorem iterationData {wide : Bool} {base : Val} {s : Cpu}
    (image : ImageLoaded base s.mem) (live : s.ms = none)
    (pc : s.rip = sitePC base (loopSite wide))
    (canJump : canonical (sitePC base (exitTarget wide)) = true) :
    dataLog (iteration wide) s = [(true, s.regs.rsi, width wide)] := by
  cases wide
  · have regs := (byteBranch image live pc canJump).2.2.1
    change [(true, (step instructions[19]! (step instructions[18]! s)).regs.rsi + 0#64 + 0#64, 1)] =
      [(true, s.regs.rsi, 1)]
    rw [BitVec.add_zero, BitVec.add_zero, congrArg Regs.rsi regs]
  · have regs := (compareBranch .word image live pc canJump).2.2.1
    change [(true, (step instructions[13]! (step instructions[12]! s)).regs.rsi + 0#64 + 0#64, 8)] =
      [(true, s.regs.rsi, 8)]
    rw [BitVec.add_zero, BitVec.add_zero]
    exact congrArg (fun r : Regs => [(true, r.rsi, 8)]) regs

theorem repeatData {wide : Bool} {base : Val} {s t : Cpu} (n : Nat)
    (run : Run base ((List.replicate n (iteration wide)).flatten) s t)
    (image : ImageLoaded base s.mem) (canJump : canonical (sitePC base (exitTarget wide)) = true)
    (enough : width wide * n ≤ s.regs.r8.toNat) (zero : s.regs.rax = 0#64)
    (loopValid : canonical (sitePC base (loopSite wide)) = true)
    (allowed : CanStore wide base s.regs.rsi n) :
    dataLog ((List.replicate n (iteration wide)).flatten) s =
      (List.range n).map (fun k => (true, s.regs.rsi + BitVec.ofNat 64 (width wide * k), width wide)) := by
  induction n generalizing s t with
  | zero => rfl
  | succ n ih =>
    have first := allowed 0 (by omega)
    simp only [Nat.mul_zero, BitVec.add_zero] at first
    have oneEnough : width wide ≤ s.regs.r8.toNat := by
      rw [Nat.mul_succ] at enough
      omega
    have start : s.rip = sitePC base (loopSite wide) ∧ s.ms = none := by
      cases wide <;> cases run with
      | next first _ => cases first with | exec h live _ => exact ⟨h, live⟩
    obtain ⟨u, one, pc, running, _, loaded, regs⟩ :=
      pass image start.2 start.1 oneEnough zero canJump loopValid first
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
    obtain ⟨v, rest, _, _, _, _, _⟩ := repeatPass n loaded running pc less
      ((congrArg Regs.rax regs).trans zero) canJump loopValid next
    rw [List.replicate_succ, List.flatten_cons, one.dataAppend, iterationData image start.2 start.1 canJump,
      ih rest loaded less ((congrArg Regs.rax regs).trans zero) next, List.range_succ_eq_map, dst]
    simp only [List.singleton_append, List.map_cons, List.map_map, Nat.mul_zero, 
      BitVec.add_zero]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, Nat.mul_succ, BitVec.add_assoc, ← BitVec.ofNat_add,
      Nat.add_comm (width wide)]

private theorem observationMatch (s t : Cpu) (i : Instr) (pc : s.rip = t.rip)
    (same : (Observation.data (observe s i)) = (Observation.data (observe t i))) : observe s i = observe t i := by
  unfold Libp2p.VarintPut.X86_64.observe at same ⊢
  split at same <;> simp [Observation.data] at same <;> simp_all

private theorem observationCount (s t : Cpu) (i : Instr) :
    (Observation.data (observe s i)).length = (Observation.data (observe t i)).length := by
  unfold Libp2p.VarintPut.X86_64.observe
  split <;> simp [Observation.data]

theorem Run.public {base : Val} {sites : List Site} {s t a b : Cpu}
    (first : Run base sites s a) (second : Run base sites t b)
    (same : dataLog sites s = dataLog sites t) :
    logEvents sites s = logEvents sites t := by
  induction first generalizing t b with
  | refl => rfl
  | @next i s u a rest head tail ih =>
    cases second with
    | next head' tail' =>
      cases head with
      | exec pc _ _ =>
        cases head' with
        | exec pc' _ _ =>
          simp only [dataLog, logEvents, List.flatMap_cons] at same
          let inst := instructions[i.val]!
          have count := observationCount s t inst
          have reads : (Observation.data (observe s inst)) = (Observation.data (observe t inst)) :=
            (List.append_inj same count).1
          have restData : dataLog rest (step inst s) = dataLog rest (step inst t) :=
            (List.append_inj same count).2

          change observe s inst :: logEvents rest (step inst s) =
            observe t inst :: logEvents rest (step inst t)
          rw [observationMatch s t inst (pc.trans pc'.symm) reads, ih tail' restData]

end Libp2p.Zero.X86_64
