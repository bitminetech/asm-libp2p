import Proofs.ByteComparisonX86_64Matched

namespace Libp2p.ByteComparison.X86_64

open X86
open ByteEquality.X86_64 (descriptor)

def Ready (s q : Cpu) : Prop :=
  q.mem = s.mem ∧ q.regs.rsp = s.regs.rsp - 8#64 ∧
  q.regs.rdi = s.regs.rdi ∧ q.regs.rcx = s.regs.rcx ∧
  q.regs.r8 = (descriptor s).count ∧ q.regs.r9 = rightLength s

private theorem guard_keeps {s q t : Cpu} (side : GuardSide) (ready : Ready s q)
    (memory : t.mem = q.mem) (regs : t.regs = {q.regs with r10 := side.extent q - side.offset q}) :
    Ready s t := by
  obtain ⟨mem, sp, jobBase, out, lhs, rhs⟩ := ready
  exact ⟨memory.trans mem, by rw [regs]; exact sp, by rw [regs]; exact jobBase,
    by rw [regs]; exact out, by rw [regs]; exact lhs, by rw [regs]; exact rhs⟩

def bad (side : GuardSide) (q : Cpu) : Prop :=
  side.failedOffset q ∨ side.failedLength q

instance (side : GuardSide) (q : Cpu) : Decidable (bad side q) :=
  inferInstanceAs (Decidable (_ ∨ _))

private theorem good_iff {s q : Cpu} (ready : Ready s q) :
    (job s).Valid ↔ ¬bad .left q ∧ ¬bad .right q := by
  obtain ⟨mem, _, pointer, _, left, right⟩ := ready
  have l0 : GuardSide.left.extent q = (descriptor s).leftExtent := by
    change q.mem.readSize .q (q.regs.rdi + 0#64) = _
    rw [mem, pointer, BitVec.add_zero]
    rfl
  have l1 : GuardSide.left.offset q = (descriptor s).leftOffset := by
    change q.mem.readSize .q (q.regs.rdi + 8#64) = _
    rw [mem, pointer]; rfl
  have r0 : GuardSide.right.extent q = (descriptor s).rightExtent := by
    change q.mem.readSize .q (q.regs.rdi + 16#64) = _
    rw [mem, pointer]; rfl
  have r1 : GuardSide.right.offset q = (descriptor s).rightOffset := by
    change q.mem.readSize .q (q.regs.rdi + 24#64) = _
    rw [mem, pointer]; rfl
  have regL : q.regs.get GuardSide.left.lenReg = (descriptor s).count := left
  have regR : q.regs.get GuardSide.right.lenReg = rightLength s := right
  simp only [bad, GuardSide.failedOffset, GuardSide.failedLength, l0, l1, r0, r1, regL, regR, not_or]
  change ((descriptor s).leftOffset.toNat + (descriptor s).count.toNat ≤ (descriptor s).leftExtent.toNat ∧
    (descriptor s).rightOffset.toNat + (rightLength s).toNat ≤ (descriptor s).rightExtent.toNat) ↔ _
  by_cases l : (descriptor s).leftExtent.toNat < (descriptor s).leftOffset.toNat
  · omega
  by_cases r : (descriptor s).rightExtent.toNat < (descriptor s).rightOffset.toNat
  · omega
  rw [Copy.subtraction_nat _ _ (by omega : (descriptor s).leftOffset.toNat ≤ (descriptor s).leftExtent.toNat),
    Copy.subtraction_nat _ _ (by omega : (descriptor s).rightOffset.toNat ≤ (descriptor s).rightExtent.toNat)]
  omega

private theorem mismatch_ref {s : Cpu} (mismatch : (descriptor s).count ≠ rightLength s) :
    outcome s = if (job s).Valid then some false else none := by
  unfold outcome
  apply evaluate_different_lengths
  exact fun e => mismatch (BitVec.eq_of_toNat_eq e)

def publicReady (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp - 8#64, r8 := (descriptor s).count, r9 := rightLength s}}

def guardSites (s : Cpu) : List Site :=
  let q := publicReady s
  GuardSide.left.sites q ++ if bad .left q then [] else GuardSide.right.sites q

def mismatchSites (s : Cpu) : List Site :=
  [0, 1, 2, 3, 4] ++ guardSites s ++ (if (job s).Valid then [15, 16, 17] else [18, 19]) ++ [21, 22]

private theorem ready_bad {s a : Cpu} (ready : Ready s a) (side : GuardSide) :
    bad side a ↔ bad side (publicReady s) := by
  obtain ⟨mem, _, pointer, _, left, right⟩ := ready
  have length : a.regs.get side.lenReg = (publicReady s).regs.get side.lenReg := by
    cases side
    · exact left
    · exact right
  simp only [bad, GuardSide.failedOffset, GuardSide.failedLength, GuardSide.extent, GuardSide.offset, mem, pointer, length]
  rfl

private theorem ready_sites {s a : Cpu} (ready : Ready s a) (side : GuardSide) :
    side.sites a = side.sites (publicReady s) := by
  have fail : side.failedOffset a ↔ side.failedOffset (publicReady s) := by
    simp only [GuardSide.failedOffset, GuardSide.extent, GuardSide.offset, ready.1, ready.2.2.1]
    rfl
  simp only [GuardSide.sites, fail]

private theorem guards {base : Val} {s q : Cpu} (entry : Entry base s) (ready : Ready s q)
    (live : q.ms = none) (pc : q.rip = sitePC base 5) :
    ∃ u, Run base (guardSites s) q u ∧ Ready s u ∧ u.ms = none ∧
      u.rip = sitePC base (if (job s).Valid then 15 else 18) := by
  have img : ImageLoaded base q.mem := by rw [ready.1]; exact entry.image
  obtain ⟨u, front, p, l, m, g⟩ := sideGuard .left img live pc (entry.canonicalPC 18)
  have left := guard_keeps .left ready m g
  by_cases failed : GuardSide.left.failedOffset q ∨ GuardSide.left.failedLength q
  · have no : ¬(job s).Valid := fun h => ((good_iff ready).mp h).1 failed
    have badPublic := (ready_bad ready .left).mp failed
    refine ⟨u, ?_, left, l, ?_⟩
    · simpa only [guardSites, if_pos badPublic, List.append_nil, ready_sites ready .left] using front
    · simpa only [GuardSide.finalSite, if_pos failed, if_neg no] using p
  · have p' : u.rip = sitePC base 10 := by
      simp only [GuardSide.finalSite, if_neg failed, GuardSide.nextSite] at p
      exact p
    have imgU : ImageLoaded base u.mem := by rw [left.1]; exact entry.image
    obtain ⟨v, back, rp, rl, rm, rg⟩ := sideGuard .right imgU l p' (entry.canonicalPC 18)
    have right := guard_keeps .right left rm rg
    have safeLeft : ¬bad .left u := by
      intro h
      have sides : bad .left u ↔ bad .left q := by
        have equivalence (side : GuardSide) : bad side u ↔ bad side q := by
          have pointer : u.regs.rdi = q.regs.rdi := by rw [g]
          have length : u.regs.get side.lenReg = q.regs.get side.lenReg := by rw [g]; cases side <;> rfl
          simp only [bad, GuardSide.failedOffset, GuardSide.failedLength, GuardSide.extent, GuardSide.offset, m, pointer, length]
        exact equivalence .left
      exact failed (sides.mp h)
    have safePublic := fun h => failed ((ready_bad ready .left).mpr h)
    refine ⟨v, ?_, right, rl, ?_⟩
    · simpa only [guardSites, if_neg safePublic, ready_sites ready .left, ready_sites left .right] using front.trans back
    · by_cases badRight : GuardSide.right.failedOffset u ∨ GuardSide.right.failedLength u
      · have no : ¬(job s).Valid := fun h => ((good_iff left).mp h).2 badRight
        simpa only [GuardSide.finalSite, if_pos badRight, if_neg no] using rp
      · have yes : (job s).Valid := (good_iff left).mpr ⟨safeLeft, badRight⟩
        simpa only [GuardSide.finalSite, if_neg badRight, if_pos yes, GuardSide.nextSite] using rp


theorem unmatched {base : Val} {s : Cpu} (entry : Entry base s)
    (mismatch : (descriptor s).count ≠ rightLength s) :
    ∃ t, Run base (mismatchSites s) s t ∧ t.rip = returnAddress s ∧ t.ms = none ∧
      t.regs.rsp = s.regs.rsp + 8#64 ∧
      t.mem = resultMemory base s (outcome s) false ∧ t.regs.rax = statusWord (outcome s) := by
  obtain ⟨q, dispatchRun, dPC, dMem, dLive, dRegs⟩ :=
    dispatch entry.image entry.live entry.pc (entry.canonicalPC 20)
  rw [if_neg mismatch] at dPC
  have shape : Ready s q :=
    ⟨dMem, by rw [dRegs], by rw [dRegs], by rw [dRegs], by rw [dRegs], by rw [dRegs]⟩
  obtain ⟨p, guardRun, ready, pLive, pPC⟩ := guards entry shape dLive dPC
  have image : ImageLoaded base p.mem := by rw [ready.1]; exact entry.image
  have prep : ∃ u, Run base (if (job s).Valid then [15, 16, 17] else [18, 19]) p u ∧ u.rip = sitePC base 21 ∧ u.ms = none ∧
      u.mem = resultMemory base s (outcome s) false ∧
      u.regs.rsp = s.regs.rsp - 8#64 ∧ u.regs.rax = statusWord (outcome s) := by
    have reference := mismatch_ref mismatch
    by_cases valid : (job s).Valid
    · rw [if_pos valid] at pPC reference
      have memory : p.mem.writeSize .q p.regs.rcx 0 = resultMemory base s (outcome s) false := by
        rw [ready.1, ready.2.2.2.1, reference]
        rfl
      have stable : ImageLoaded base (p.mem.writeSize .q p.regs.rcx 0) := by
        rw [memory]
        exact result_keeps_image entry _ false
      obtain ⟨u, localRun, pc, live, regs, out⟩ :=
        accept_path image pLive pPC (entry.canonicalPC 21) stable
      exact ⟨u, by simpa only [if_pos valid] using localRun, pc, live, out.trans memory, by rw [regs]; exact ready.2.1,
        by rw [regs, reference]; rfl⟩
    · rw [if_neg valid] at pPC reference
      obtain ⟨u, localRun, pc, live, regs, out⟩ := reject_path image pLive pPC (entry.canonicalPC 21)
      exact ⟨u, by simpa only [if_neg valid] using localRun, pc, live, by rw [out, ready.1, reference]; rfl,
        by rw [regs]; exact ready.2.1, by rw [regs, reference]; rfl⟩
  obtain ⟨u, localRun, pc, live, memory, sp, status⟩ := prep
  obtain ⟨t, back, ret, running, rsp, bytes, code, _⟩ := finish entry false pc live memory sp status
  exact ⟨t, by simpa only [mismatchSites, List.append_assoc] using
    dispatchRun.trans (guardRun.trans (localRun.trans back)), ret, running, rsp, bytes, code⟩

#print axioms unmatched

end Libp2p.ByteComparison.X86_64
