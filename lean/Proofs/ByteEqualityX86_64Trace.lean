import Models.ByteEqualityX86_64Trace
import Proofs.ByteEqualityX86_64Setup

namespace Libp2p.ByteEquality.X86_64

open X86
open Libp2p.VarintPut.X86_64 (Observation)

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
      unfold observe
      split <;> simp [pc]

theorem firstReturn {base stop : Val} {s t : Cpu} {sites : List Site}
    (run : Run base sites s t) (outside : ∀ site : Site, stop ≠ sitePC base site) :
    BeforeReturn base stop sites.length s t := by
  induction run with
  | refl => exact .done _
  | next one _ ih =>
    cases one with
    | exec pc live fetched =>
      exact .next (by rw [pc]; exact Ne.symm (outside _)) (.exec pc live fetched) ih

private theorem observationMatch (s t : Cpu) (i : Instr) (pc : s.rip = t.rip)
    (same : (access (observe s i)) = (access (observe t i))) : observe s i = observe t i := by
  unfold observe at same ⊢
  split at same <;> simp [access] at same <;> simp_all

private theorem observationCount (s t : Cpu) (i : Instr) :
    (access (observe s i)).length = (access (observe t i)).length := by
  unfold observe
  split <;> simp [access]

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
          have reads : (access (observe s inst)) = (access (observe t inst)) :=
            (List.append_inj same count).1
          have restData : dataLog rest (step inst s) = dataLog rest (step inst t) :=
            (List.append_inj same count).2

          change observe s inst :: logEvents rest (step inst s) =
            observe t inst :: logEvents rest (step inst t)
          rw [observationMatch s t inst (pc.trans pc'.symm) reads, ih tail' restData]

def loopData (left right : Val) (start : Nat) : Nat → List Access
  | 0 => []
  | n + 1 => [(false, left + BitVec.ofNat 64 start, 1),
      (false, right + BitVec.ofNat 64 start, 1)] ++ loopData left right (start + 1) n

theorem iterationData {base : Val} {s : Cpu}
    (image : ImageLoaded base s.mem) (live : s.ms = none)
    (pc : s.rip = sitePC base 19) (done : canonical (sitePC base 28) = true) :
    dataLog loopSites s = [(false, s.regs.rsi, 1), (false, s.regs.rdx, 1)] := by
  let a := step instructions[20]! (step instructions[19]! s)
  obtain ⟨_, _, regs, _, alive⟩ := byteBranch image live pc done
  change a.regs = s.regs at regs
  obtain ⟨leftRegs, _, _, _⟩ := readLeft a alive
  change [(false, a.regs.rsi + 0#64 + 0#64, 1),
    (false, (step instructions[21]! a).regs.rdx + 0#64 + 0#64, 1)] = _
  rw [leftRegs, regs, BitVec.add_zero, BitVec.add_zero, BitVec.add_zero, BitVec.add_zero]

theorem repeatData {base originL originR : Val} {s : Cpu} (start n : Nat)
    (image : ImageLoaded base s.mem) (live : s.ms = none)
    (entry : s.rip = sitePC base 19) (enough : n ≤ s.regs.r10.toNat)
    (ptrL : s.regs.rsi = originL + BitVec.ofNat 64 start)
    (ptrR : s.regs.rdx = originR + BitVec.ofNat 64 start)
    (acc : s.regs.r8 = (prefixDifference (byteAt s.mem originL) (byteAt s.mem originR) start).zeroExtend 64)
    (doneCanonical : canonical (sitePC base 28) = true)
    (loopCanonical : canonical (sitePC base 19) = true) :
    dataLog ((List.replicate n loopSites).flatten) s = loopData originL originR start n := by
  induction n generalizing start s with
  | zero => rfl
  | succ n ih =>
    have nonzero : s.regs.r10 ≠ 0#64 := by
      intro empty
      rw [empty] at enough
      change n + 1 ≤ 0 at enough
      omega
    obtain ⟨u, one, pc, alive, mem, regs⟩ :=
      bytePass _ image live entry nonzero acc doneCanonical loopCanonical
    have shortened : u.regs.r10.toNat = s.regs.r10.toNat - 1 := by
      rw [regs]
      apply Libp2p.Copy.subtraction_nat
      change 1 ≤ _
      omega
    have left : u.regs.rsi = originL + BitVec.ofNat 64 (start + 1) := by
      rw [regs]
      change s.regs.rsi + 1 = _
      rw [ptrL, BitVec.ofNat_add, BitVec.add_assoc]
      rfl
    have right : u.regs.rdx = originR + BitVec.ofNat 64 (start + 1) := by
      rw [regs]
      change s.regs.rdx + 1 = _
      rw [ptrR, BitVec.ofNat_add, BitVec.add_assoc]
      rfl
    have accNext : u.regs.r8 =
        (prefixDifference (byteAt u.mem originL) (byteAt u.mem originR) (start + 1)).zeroExtend 64 := by
      rw [regs, ptrL, ptrR, mem, prefixDifference, byteAt, byteAt]
    change Run base loopSites s u at one
    rw [List.replicate_succ, List.flatten_cons, one.dataAppend,
      iterationData image live entry doneCanonical, ptrL, ptrR,
      ih (start + 1) (mem ▸ image) alive pc (by rw [shortened]; omega) left right accNext]
    rfl

end Libp2p.ByteEquality.X86_64
