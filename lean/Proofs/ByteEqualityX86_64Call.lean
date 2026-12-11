import Proofs.ByteEqualityX86_64Data
import Proofs.Baseline

namespace Libp2p.ByteEquality.X86_64

open X86 Discv5.Baseline

def leftRegion (s : Cpu) : Region := ⟨s.regs.rsi, (descriptor s).leftExtent.toNat⟩
def rightRegion (s : Cpu) : Region := ⟨s.regs.rdx, (descriptor s).rightExtent.toNat⟩

def snapshot (mem : Mem) (span : Region) : ByteArray :=
  ⟨Array.ofFn fun i : Fin span.size => UInt8.ofBitVec (byteAt mem span.base i.val)⟩

theorem snapshot_size (mem : Mem) (span : Region) : (snapshot mem span).size = span.size := by
  simp [snapshot, ByteArray.size]

def outcome (s : Cpu) : Option Bool :=
  evaluate (descriptor s).toJob (snapshot s.mem (leftRegion s)) (snapshot s.mem (rightRegion s))
    (snapshot_size _ _) (snapshot_size _ _)

def resultValue (same : Bool) : Val := if same then 1 else 0

def resultMemory (s : Cpu) : Mem :=
  match outcome s with
  | none => s.mem
  | some same => s.mem.writeSize .q s.regs.rcx (resultValue same)

def expectedStatus (s : Cpu) : Val := if (outcome s).isSome then 0 else 1

def callSites (j : Descriptor) : List Site :=
  setupSites j ++ if j.toJob.Valid then
    (List.replicate j.count.toNat loopSites).flatten ++ [19, 20, 28, 29, 30, 31, 32, 33, 34, 35]
  else [36, 37]

theorem snapshot_get (mem : Mem) (span : Discv5.Baseline.Region) (i : Nat) (h : i < span.size) :
    (snapshot mem span)[i]'(by rw [snapshot_size]; exact h) =
      UInt8.ofBitVec (byteAt mem span.base i) := by
  change (Array.ofFn (fun j : Fin span.size => UInt8.ofBitVec (byteAt mem span.base j.val)))[i]'_
    = _
  rw [Array.getElem_ofFn]

theorem resultWord {s : Cpu} (good : (descriptor s).toJob.Valid) :
    let j := descriptor s
    let lhs := byteAt s.mem (s.regs.rsi + j.leftOffset)
    let rhs := byteAt s.mem (s.regs.rdx + j.rightOffset)
    outcome s = some (decide (prefixDifference lhs rhs j.count.toNat = 0#8)) := by
  dsimp only
  unfold outcome
  apply evaluate_valid _ _ _ _ _ good
  · intro i hi
    change i < (descriptor s).count.toNat at hi
    have inside : (descriptor s).leftOffset.toNat + i < (leftRegion s).size := by
      have h := good.1
      change (descriptor s).leftOffset.toNat + (descriptor s).count.toNat ≤
        (descriptor s).leftExtent.toNat at h
      change (descriptor s).leftOffset.toNat + _ < (descriptor s).leftExtent.toNat
      omega
    change _ = ((snapshot s.mem (leftRegion s))[(descriptor s).leftOffset.toNat + i]'(
      by rw [snapshot_size]; exact inside)).toBitVec
    rw [snapshot_get s.mem (leftRegion s) _ inside]
    change _ = UInt8.toBitVec (UInt8.ofBitVec (byteAt s.mem (s.regs.rsi) _))
    simp [byteAt, BitVec.ofNat_add, BitVec.add_assoc]
  · intro i hi
    change i < (descriptor s).count.toNat at hi
    have inside : (descriptor s).rightOffset.toNat + i < (rightRegion s).size := by
      have h := good.2
      change (descriptor s).rightOffset.toNat + (descriptor s).count.toNat ≤
        (descriptor s).rightExtent.toNat at h
      change (descriptor s).rightOffset.toNat + _ < (descriptor s).rightExtent.toNat
      omega
    change _ = ((snapshot s.mem (rightRegion s))[(descriptor s).rightOffset.toNat + i]'(
      by rw [snapshot_size]; exact inside)).toBitVec
    rw [snapshot_get s.mem (rightRegion s) _ inside]
    change _ = UInt8.toBitVec (UInt8.ofBitVec (byteAt s.mem (s.regs.rdx) _))
    simp [byteAt, BitVec.ofNat_add, BitVec.add_assoc]

def callData (s : Cpu) : List Access :=
  let j := descriptor s
  (setupSites j).flatMap (fixedData s.regs.rdi s.regs.rcx s.regs.rsp) ++
    if j.toJob.Valid then
      loopData (s.regs.rsi + j.leftOffset) (s.regs.rdx + j.rightOffset) 0 j.count.toNat ++
        [(true, s.regs.rcx, 8), (false, s.regs.rsp, 8)]
    else [(false, s.regs.rsp, 8)]

set_option maxHeartbeats 1600000 in
theorem call {base : Val} {s : Cpu}
    (image : ImageLoaded base s.mem) (live : s.ms = none) (pc : s.rip = sitePC base 0)
    (reject : canonical (sitePC base 36) = true) (done : canonical (sitePC base 28) = true)
    (loop : canonical (sitePC base 19) = true)
    (codeApart : CodeApart base s.regs.rcx) (returnApart : ReturnApart s.regs.rsp s.regs.rcx)
    (returnCanonical : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    ∃ t, Run base (callSites (descriptor s)) s t ∧
      t.rip = s.mem.readSize .q s.regs.rsp ∧ t.ms = none ∧
      t.mem = resultMemory s ∧ t.regs.rax = expectedStatus s ∧ t.regs.rsp = s.regs.rsp + 8 ∧
      ((descriptor s).toJob.Valid → t.regs.r8 = 0#64 ∧ t.regs.r9 = 0#64) ∧
      dataLog (callSites (descriptor s)) s = callData s := by
  let j := descriptor s
  obtain ⟨a, setup, aMem, aLive, aStack, aOut, aCheck⟩ := prepare image live pc reject
  have aImage : ImageLoaded base a.mem := aMem ▸ image
  by_cases good : (descriptor s).toJob.Valid
  · rw [if_pos good] at aCheck
    obtain ⟨aPC, aCount, aLeft, aRight, aAcc⟩ := aCheck
    let lhs := s.regs.rsi + j.leftOffset
    let rhs := s.regs.rdx + j.rightOffset
    obtain ⟨b, passes, bPC, bLive, bMem, _, _, bCount, bAcc, _, bOut, bStack⟩ :=
      repeatPass (originL := lhs) (originR := rhs) 0 j.count.toNat aImage aLive aPC
        (by rw [aCount]; exact Nat.le_refl _) (by simpa using aLeft) (by simpa using aRight)
        (by simpa [prefixDifference] using aAcc) done loop
    have bZero : b.regs.r10 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [bCount, aCount]
      simp [j]
    let d := prefixDifference (byteAt s.mem lhs) (byteAt s.mem rhs) j.count.toNat
    have acc : b.regs.r8 = d.zeroExtend 64 := by simpa only [Nat.zero_add, bMem, aMem] using bAcc
    obtain ⟨exit, exitPC, exitRegs, exitMem, exitLive⟩ :=
      byteBranch (bMem ▸ aImage) bLive bPC done
    let c := step instructions[20]! (step instructions[19]! b)
    have cPC : c.rip = sitePC base 28 := by simpa only [bZero, if_pos rfl] using exitPC
    have cAcc : c.regs.r8 = d.zeroExtend 64 := by rw [show c.regs = _ from exitRegs]; exact acc
    have geom : c.regs.rcx = s.regs.rcx ∧ c.regs.rsp = s.regs.rsp ∧ c.mem = s.mem :=
      ⟨(show c.regs = _ from exitRegs) ▸ bOut.trans aOut,
       (show c.regs = _ from exitRegs) ▸ bStack.trans aStack, exitMem.trans (bMem.trans aMem)⟩
    obtain ⟨t, finish, ret, alive, mem, regs⟩ := successful d
      (exitMem ▸ bMem ▸ aImage) exitLive cPC cAcc
      (geom.1.symm ▸ codeApart) (geom.2.1.symm ▸ geom.1.symm ▸ returnApart)
      (by rw [geom.2.2, geom.2.1]; exact returnCanonical)
    have reference : outcome s = some (decide (d = 0#8)) := resultWord good
    refine ⟨t, ?_, ?_, alive, ?_, ?_, ?_, ?_, ?_⟩
    · rw [callSites, if_pos good]
      exact setup.trans (passes.trans (exit.trans finish))
    · rw [ret, geom.2.2, geom.2.1]
    · rw [mem, geom.2.2, geom.1, resultMemory, reference]
      by_cases zero : d = 0#8 <;> simp [zero, resultValue]
    · rw [regs]; simp [expectedStatus, reference]
    · rw [regs]; exact congrArg (· + 8) geom.2.1
    · intro _
      rw [regs]
      exact ⟨rfl, rfl⟩
    · have setupData := setup.fixedData (setupFixed _)
      have loopDataExact := repeatData (originL := lhs) (originR := rhs) 0 j.count.toNat
        aImage aLive aPC (by rw [aCount]; exact Nat.le_refl _) (by simpa using aLeft)
        (by simpa using aRight) (by simpa [prefixDifference] using aAcc) done loop
      have finalPath : Run base [19, 20, 28, 29, 30, 31, 32, 33, 34, 35] b t := exit.trans finish
      have finalData := finalPath.fixedData (by simp [FixedSites])
      change dataLog [19, 20, 28, 29, 30, 31, 32, 33, 34, 35] b =
        [(true, b.regs.rcx, 8), (false, b.regs.rsp, 8)] at finalData
      rw [callSites, if_pos good, setup.dataAppend, setupData, passes.dataAppend,
        loopDataExact, finalData, bOut, aOut, bStack, aStack, callData, if_pos good]
  · rw [if_neg good] at aCheck
    obtain ⟨t, run, ret, regs, mem, alive⟩ :=
      rejected aImage aLive aCheck (by rw [aMem, aStack]; exact returnCanonical)
    have reference : outcome s = none := by
      unfold outcome evaluate
      exact dif_neg good
    refine ⟨t, ?_, ?_, alive, ?_, ?_, ?_, fun h => False.elim (good h), ?_⟩
    · rw [callSites, if_neg good]
      exact setup.trans run
    · rw [ret, aMem, aStack]
    · rw [mem, aMem, resultMemory, reference]
    · rw [regs]; simp [expectedStatus, reference]
    · rw [regs]; exact congrArg (· + 8) aStack
    · have rejectedData := run.fixedData (by simp [FixedSites])
      change dataLog [36, 37] a = [(false, a.regs.rsp, 8)] at rejectedData
      rw [callSites, if_neg good, setup.dataAppend, setup.fixedData (setupFixed _),
        rejectedData, aStack, callData, if_neg good]

end Libp2p.ByteEquality.X86_64
