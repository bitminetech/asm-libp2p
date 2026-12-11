import Proofs.ZeroRISCV64Descriptor

namespace Libp2p.Zero.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.Copy.RISCV64 (GPR Word)
open Libp2p.VarintPut.RISCV64 (patchWord patchByte)

def width (wide : Bool) : Nat := if wide then 8 else 1

def head (wide : Bool) : Index := if wide then 10 else 15

def iteration (wide : Bool) : List Index :=
  if wide then [10, 11, 12, 13, 14] else [15, 16, 17, 18, 19]

def storeState (p : Placement) (base dst : Address) (wide : Bool) (s : Machine) : Machine :=
  if wide then
    put (patchWord (staged base 11 s) (p.physical dst) 0) .PC (sequentialTarget base 11)
  else
    put (patchByte (staged base 16 s) (p.physical dst) 0) .PC (sequentialTarget base 16)

def storeMem (p : Placement) (wide : Bool) (dst : Address) (s : Machine) : Machine :=
  if wide then patchWord s (p.physical dst) 0 else patchByte s (p.physical dst) 0

private theorem nextSite {base : Address} {i j : Index} (offset :
    (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    sequentialTarget base i = sitePC base j := by
  simp only [sequentialTarget, sitePC, BitVec.add_assoc, ← BitVec.ofNat_add, offset]

private theorem fallthroughGet (base : Address) (i : Index) (s : Machine) (q : GPR) :
    q.get (fallthrough base i s) = q.get s := by
  simp [fallthrough, staged, GPR.getPC, GPR.getNext]

private theorem storeGet (p : Placement) (base dst : Address) (wide : Bool) (s : Machine) (q : GPR) :
    q.get (storeState p base dst wide s) = q.get s := by
  cases wide <;> rw [storeState] <;> simp only [Bool.false_eq_true, if_false, if_true, GPR.getPC]
  all_goals
    change q.get (put s .nextPC _) = q.get s
    exact q.getNext _ _

private theorem branchGet (base : Address) (i t : Index) (s : Machine) (q : GPR) :
    q.get (branchState base i t s) = q.get s := by
  simp [branchState, staged, GPR.getPC, GPR.getNext]

private theorem quiet1 {i : Index} (h : AccessFree i) : ∀ j ∈ [i], AccessFree j := by
  intro j member
  exact List.mem_singleton.mp member ▸ h

private theorem quiet3 {i j k : Index} (a : AccessFree i) (b : AccessFree j) (c : AccessFree k) :
    ∀ t ∈ [i,j,k], AccessFree t := by
  intro t member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl <;> assumption

theorem Frame.pass {p : Placement} {base dst : Address} {s t : Machine}
    {inputs : List Region} {output : Region} (wide : Bool) (frame : Frame p output s t)
    (boundary : Boundary p s base inputs output) (code : InvocationCode p base s)
    (pc : t.regs.get? .PC = some (sitePC base (head wide)))
    {remaining : Word} (address : GPR.source.get t = some dst)
    (count : GPR.sourceOffset.get t = some remaining)
    (limit : wide = true → GPR.count.get t = some 8)
    (enough : width wide ≤ remaining.toNat) (range : Span output dst (width wide))
    (alignment : wide = true → dst.toNat % 8 = 0) :
    ∃ u, LocalAccess p base inputs output (iteration wide) [⟨dst, width wide, true⟩] t u ∧
      Frame p output s u ∧ u.regs.get? .PC = some (sitePC base (head wide)) ∧
      u.mem = (storeMem p wide dst t).mem ∧
      GPR.source.get u = some (dst + BitVec.ofNat 64 (width wide)) ∧
      GPR.sourceOffset.get u = some (remaining - BitVec.ofNat 64 (width wide)) ∧
      GPR.count.get u = GPR.count.get t := by
  let store : Index := if wide then 11 else 16
  let advance : Index := if wide then 12 else 17
  let subtract : Index := if wide then 13 else 18
  let jump : Index := if wide then 14 else 19
  let n := BitVec.ofNat 64 (width wide)
  let a := fallthrough base (head wide) t
  let b := storeState p base dst wide a
  let c := linearState base advance .source (dst + n) b
  let d := linearState base subtract .sourceOffset (remaining + (-n)) c
  let u := branchState base jump (head wide) d
  have check : LocalAt p base inputs output (head wide) t a ∧ Frame p output s a := by
    cases wide
    · have nonzero : remaining ≠ 0 := by
        intro h
        rw [h] at enough
        exact (by decide : ¬ width false ≤ (0#64).toNat) enough
      simpa only [testedState, decide_eq_false nonzero, Bool.false_eq_true, if_false, a] using
        frame.branchCompareZero boundary code pc (left := .sourceOffset) Branch.byteExit count
    · have ge : ¬ remaining.toNat < (8#64).toNat := by exact Nat.not_lt.mpr enough
      obtain ⟨walk, kept⟩ := frame.branchCompare boundary code pc
        (left := .sourceOffset) (right := .count) Branch.wordExit count (limit rfl)
      have choice : testedState base 10 15 (decide (remaining.toNat < (8#64).toNat)) t = a := by
        unfold testedState
        simp only [decide_eq_true_eq, if_neg ge]
        rfl
      change LocalAt p base inputs output 10 t
        (testedState base 10 15 (decide (remaining.toNat < (8#64).toNat)) t) at walk
      change Frame p output s
        (testedState base 10 15 (decide (remaining.toNat < (8#64).toNat)) t) at kept
      rw [choice] at walk kept
      exact ⟨walk, kept⟩
  have pcA : a.regs.get? .PC = some (sitePC base store) := by
    change (Discv5.RISCV64.LinuxRAM.put (Libp2p.Zero.RISCV64.staged base (head wide) t) .PC (sequentialTarget base (head wide))).regs.get? .PC = _
    rw [read_put, nextSite (by cases wide <;> rfl :
      (siteAt (head wide)).offset + (siteAt (head wide)).encoding.width = (siteAt store).offset)]
  have regA : GPR.source.get a = some dst := (fallthroughGet ..).trans address
  have write : LocalAccess p base inputs output [store] [⟨dst, width wide, true⟩] a b ∧ Frame p output s b := by
    cases wide
    · have inside : output.Contains dst := by simpa using range 0 (by decide)
      have step := (check.2.context boundary code).localByteStore boundary pcA regA inside
      refine ⟨LocalAccess.single step (byteStoreAccess regA), ?_⟩
      exact (((check.2.staged base 16).patch dst 0 inside (boundary.ordinaryOutput _ inside)).put .PC _ rfl)
    · have step := (check.2.context boundary code).localWordStore boundary pcA regA range (alignment rfl)
      exact ⟨LocalAccess.single step (wordStoreAccess regA),
        (((check.2.staged base 11).patchWord boundary dst 0 range).put .PC _ rfl)⟩
  have pcB : b.regs.get? .PC = some (sitePC base advance) := by
    cases wide <;> change (Discv5.RISCV64.LinuxRAM.put _ .PC (sequentialTarget base store)).regs.get? .PC = _
    all_goals rw [read_put, nextSite (by rfl : (siteAt store).offset + (siteAt store).encoding.width = (siteAt advance).offset)]
  have regB : GPR.source.get b = some dst := (storeGet ..).trans regA
  have advanceInst : Immediate advance (.Regidx GPR.source.index) (.Regidx GPR.source.index) (· + n) := by
    cases wide
    · exact .nextByte
    · exact .nextWord
  obtain ⟨advanceStep, frameC⟩ := write.2.immediate boundary code pcB advanceInst regB rfl
  have pcC : c.regs.get? .PC = some (sitePC base subtract) := linearPC (nextSite (by cases wide <;> rfl))
  have countC : GPR.sourceOffset.get c = some remaining := by
    rw [linearOther (by decide : GPR.sourceOffset ≠ .source), storeGet, fallthroughGet]
    exact count
  have subtractInst : Immediate subtract (.Regidx GPR.sourceOffset.index)
      (.Regidx GPR.sourceOffset.index) (· + (-n)) := by
    cases wide
    · exact .countByte
    · exact .countWord
  obtain ⟨subtractStep, frameD⟩ := frameC.immediate boundary code pcC subtractInst countC rfl
  have pcD : d.regs.get? .PC = some (sitePC base jump) := linearPC (nextSite (by cases wide <;> rfl))
  have jumpInst : JumpBack jump (head wide) := by
    cases wide
    · exact .byte
    · exact .word
  have back := (frameD.context boundary code).localJump boundary pcD jumpInst
  have firstPath := (LocalRun.single check.1).accessFree (quiet1 (by cases wide <;> exact True.intro))
  have tail := (LocalRun.step advanceStep (.step subtractStep (.single back))).accessFree
    (quiet3 (by cases wide <;> exact True.intro) (by cases wide <;> exact True.intro) (by cases wide <;> exact True.intro))
  refine ⟨u, ?_, frameD.branch base jump (head wide), read_put _ _ _, ?_, ?_, ?_, ?_⟩
  · have trail := firstPath.append (write.1.append tail)
    cases wide <;> exact trail
  · cases wide <;> rfl
  · rw [show u = branchState base jump (head wide) d from rfl, branchGet]
    change GPR.source.get (linearState base subtract .sourceOffset (remaining + (-n)) c) = _
    rw [linearOther (by decide : GPR.source ≠ .sourceOffset)]
    exact linearGet ..
  · rw [show u = branchState base jump (head wide) d from rfl, branchGet]
    change GPR.sourceOffset.get (linearState base subtract .sourceOffset (remaining + (-n)) c) = _
    rw [linearGet, BitVec.sub_eq_add_neg]
  · rw [show u = branchState base jump (head wide) d from rfl, branchGet]
    change GPR.count.get (linearState base subtract .sourceOffset (remaining + (-n)) c) = _
    rw [linearOther (by decide : GPR.count ≠ .sourceOffset)]
    change GPR.count.get (linearState base advance .source (dst + n) b) = _
    rw [linearOther (by decide : GPR.count ≠ .source), storeGet, fallthroughGet]

end Libp2p.Zero.RISCV64
