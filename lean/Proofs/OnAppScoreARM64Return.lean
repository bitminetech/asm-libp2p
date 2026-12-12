import Proofs.OnAppScoreARM64Store

namespace Libp2p.OnAppScore.ARM64

open Arm64
open MplexHeader (Span Disjoint subspan)
open MplexHeader.ARM64 (sp_alignment)
open Slot.ARM64 (x3 x4 x5)
open VarintLength.ARM64 (ambient)

variable [placement : Placement] [peerPlacement : Peer.ARM64.Placement]

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

omit peerPlacement in
def finish (s t : State) : State :=
  ((((t.writeReg64 .x0 0).writeReg64 .sp s.sp).writeReg64 .x29 (s.readReg64 .x29)).writeReg64 .lr
      (s.readReg64 .lr)).setPC (s.readReg64 .lr)

omit peerPlacement in
theorem return_regs (base : Val) (t : State) (align : t.spAligned = true)
    (r0 : t.mem.canRead t.sp 8 = true) (r1 : t.mem.canRead (t.sp + 8#64) 8 = true) :
    (program base).evalInst instructions[12]! t =
      (((t.writeReg64 .sp (t.sp + 48#64)).writeReg64 .x29 (t.mem.read64 t.sp)).writeReg64 .lr
        (t.mem.read64 (t.sp + 8#64))).advancePC := by
  simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, align, r0, r1, Memory.readSized, State.writeReg]

omit peerPlacement in
theorem eval_zero (base : Val) (t : State) :
    (program base).evalInst instructions[11]! t = (t.writeReg64 .x0 0).advancePC := by
  simp [instructions, Program.evalInst, execInstWithSvc, execLogicalShift,
    State.readReg, State.writeReg, evalLogical, shiftVal, shift64]
  rfl

theorem epilogue {base s extent g t} (e : Entry base s extent g)
    (pc : t.pc = site base 11) (sp : t.sp = frame s) (live : t.status = .Running)
    (mem : t.mem = updated base s g) :
    Retires base [(site base 11, []),
      (site base 12, [(frame s, 8, false),(frame s + 8, 8, false)]), (site base 13, [])] t
      (finish s t) := by
  let a := (t.writeReg64 .x0 0).setPC (site base 12)
  let b := (((a.writeReg64 .sp s.sp).writeReg64 .x29 (s.readReg64 .x29)).writeReg64 .lr
    (s.readReg64 .lr)).setPC (site base 13)
  have loaded := mem.symm ▸ updated_loaded e
  have first : Step base t a (site base 11, []) := by
    refine retireAt 11 loaded live pc ⟨(fun _ _ _ h => nomatch h), True.intro⟩ ?_ ?_
    · refine (eval_zero base t).trans ?_
      change (t.writeReg64 .x0 0).setPC (t.pc + 4#64) = _
      rw [pc, nextSite]
    · change (t.pc, []) = _
      rw [pc]
  have asp : a.sp = frame s := sp
  have amem : a.mem = updated base s g := mem
  have align := (sp_alignment a).mpr (asp ▸ frame_aligned e)
  have r0 : a.mem.canRead a.sp 8 = true := by
    rw [amem, asp]
    apply updated_canRead
    simpa using stack_read e 0
  have r1 : a.mem.canRead (a.sp + 8#64) 8 = true := by
    rw [amem, asp]
    exact updated_canRead _ _ _ _ _ (stack_read e 1)
  have second : Step base a b (site base 12, [(frame s, 8, false),(frame s + 8, 8, false)]) := by
    refine retireAt 12 loaded live rfl ?_ ?_ ?_
    · refine ⟨?_, fun _ => align⟩
      intro p n w member
      change (p,n,w) ∈ [(a.sp,8,false),(a.sp + 8#64,8,false)] at member
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
      rcases member with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
      · exact r0
      · exact r1
    · refine (return_regs base a align r0 r1).trans ?_
      have val0 : a.mem.read64 a.sp = s.readReg64 .x29 := by
        rw [amem, asp]
        simpa using updated_word e 0
      have val1 : a.mem.read64 (a.sp + 8#64) = s.readReg64 .lr := by
        rw [amem, asp]
        exact updated_word e 1
      have restore : a.sp + 48#64 = s.sp := by rw [asp]; unfold frame; bv_omega
      rw [val0,val1,restore]
      change (((a.writeReg64 .sp s.sp).writeReg64 .x29 (s.readReg64 .x29)).writeReg64 .lr
        (s.readReg64 .lr)).setPC (site base 12 + 4#64) = _
      rw [nextSite]
    · change (site base 12, [(a.sp,8,false),(a.sp + 8#64,8,false)]) = _
      rw [asp]
      rfl
  have third : Step base b (finish s t) (site base 13, []) := by
    refine retireAt 13 loaded live rfl ⟨(fun _ _ _ h => nomatch h), True.intro⟩ ?_ rfl
    change b.setPC (b.readReg64 .lr) = _
    rfl
  exact .next first (.next second (.next third (.done _)))

theorem return_steps {base s extent g t} (e : Entry base s extent g)
    (pc : t.pc = site base 5) (sp : t.sp = frame s) (live : t.status = .Running)
    (mem : t.mem = peerMemory base s g)
    (out : t.mem.read64 (resultSlot s) = result s g) :
    Retires base (tailTrace base s g) t (finish s (afterUpdate base s g (afterLookup base s g t))) := by
  let a := afterLookup base s g t
  let b := afterUpdate base s g a
  have first := result_step e pc sp live mem out
  have select := select_step e live mem
  have last : Retires base [(site base 11, []),
      (site base 12, [(frame s,8,false),(frame s + 8,8,false)]), (site base 13, [])] b (finish s b) := by
    by_cases miss : result s g = 0
    · apply epilogue e
      · simp only [b, afterUpdate, if_pos miss]
        rfl
      · simp only [b, afterUpdate, if_pos miss]
        exact sp
      · simp only [b, afterUpdate, if_pos miss]
        exact live
      · simp only [b, afterUpdate, if_pos miss, updated]
        exact mem
    · apply epilogue e
      · simp only [b, afterUpdate, if_neg miss]
      · simp only [b, afterUpdate, if_neg miss]
        exact sp
      · simp only [b, afterUpdate, if_neg miss]
        exact live
      · simp only [b, afterUpdate, if_neg miss]
  by_cases miss : result s g = 0
  · have branch : Step base a b (site base 6, []) := by
      simpa only [a, b, afterUpdate, if_pos miss] using select
    simpa only [tailTrace, if_pos miss, List.nil_append, List.cons_append] using
      Retires.next first (.next branch last)
  · have branch : Step base a (a.setPC (site base 7)) (site base 6, []) := by
      simpa only [a, if_neg miss] using select
    have writes := store_steps e sp live mem miss
    simpa only [tailTrace, if_neg miss, List.cons_append] using
      Retires.next first (.next branch (writes.append last))

end Libp2p.OnAppScore.ARM64
