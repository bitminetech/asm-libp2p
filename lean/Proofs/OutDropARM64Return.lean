import Proofs.OutDropARM64Setup
import Requirements.OutDropARM64Equal

namespace Libp2p.OutDrop.ARM64

open Arm64
open MplexHeader (Span Disjoint subspan)
open MplexHeader.ARM64 (sp_alignment)
open MplexHeader.ARM64.Memory (Agree)
open QEvent.ARM64 (x1 x2)
open VarintLength.ARM64 (ambient)

set_option maxRecDepth 8000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

def restore (base : Addr) (s t : State) : State :=
  (((t.writeReg64 .sp s.sp).writeReg64 .x29 (s.readReg64 .x29)).writeReg64 .lr
    (s.readReg64 .lr)).setPC (site base 25)

theorem restoreRun {base : Addr} {s t : State} (e : Entry base s)
    (pc : t.pc = site base 24) (sp : t.sp = frame s) (live : t.status = .Running)
    (loaded : HasImage base t.mem)
    (fpRead : t.mem.canRead (slot s 0) 8 = true) (lrRead : t.mem.canRead (slot s 1) 8 = true)
    (fpWord : t.mem.read64 (slot s 0) = s.readReg64 .x29)
    (lrWord : t.mem.read64 (slot s 1) = s.readReg64 .lr) :
    Retires base ([24,25].map (wrapperEvent base s)) t
      ((restore base s t).setPC (s.readReg64 .lr)) := by
  have aligned := (sp_alignment t).mpr (show t.sp.toNat % 16 = 0 from sp ▸ stackAligned e)
  have atFP : t.sp = slot s 0 := by simp [sp, slot]
  have atLR : t.sp + 8#64 = slot s 1 := by simp [sp, slot]
  have p0 : t.mem.canRead t.sp 8 = true := atFP ▸ fpRead
  have p1 : t.mem.canRead (t.sp + 8#64) 8 = true := atLR ▸ lrRead
  have obs : observe t instructions[24]! = wrapperEvent base s 24 := by
    simp [observe, instructions, evalAddrMode, wrapperEvent, State.readReg64, pc, sp, slot]
  have pair : Step base t (restore base s t) (wrapperEvent base s 24) := by
    apply wrapperStep 24 loaded live pc
    · change granted t instructions[24]!
      refine ⟨?_, fun _ => aligned⟩
      intro access member
      rw [obs] at member
      simp only [wrapperEvent, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact fpRead
      · exact lrRead
    · change (program base).evalInst instructions[24]! t = _
      have effect : (program base).evalInst instructions[24]! t =
          (((t.writeReg64 .sp (t.sp + 96)).writeReg64 .x29 (t.mem.read64 t.sp)).writeReg64 .lr
            (t.mem.read64 (t.sp + 8))).advancePC := by
        simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
          State.readReg64, checkRegSPAligned, AddrMode.baseReg, aligned, p0, p1, Memory.readSized,
          State.writeReg]
      rw [effect, show t.mem.read64 t.sp = s.readReg64 .x29 by rwa [atFP],
        show t.mem.read64 (t.sp + 8) = s.readReg64 .lr by
          change t.mem.read64 (t.sp + 8#64) = _
          rwa [atLR]]
      have restored : t.sp + 96#64 = s.sp := by
        rw [sp]
        exact BitVec.sub_add_cancel _ _
      simp [restore, restored, State.advancePC, State.setPC, State.writeReg64, pc, site, BitVec.add_assoc]
    · exact obs
  have ret : Step base (restore base s t) ((restore base s t).setPC (s.readReg64 .lr))
      (wrapperEvent base s 25) := by
    apply pureWrapper (s := restore base s t) 25 loaded live rfl
    · rfl
    · trivial
    · change (restore base s t).setPC ((restore base s t).readReg64 .lr) = _
      simp [restore, State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write]
    · rfl
  exact .next pair (.next ret (.done _))

theorem slot_copy_frame {base : Addr} {s t : State} (e : Entry base s)
    (run : Copy.ARM64.Serial (callee base) (calleeState base s) t)
    (i : Fin 12) : Agree t.mem (savedFrame s savedJob) (slot s i.val) 8 := by
  intro a inside
  apply copyBufferCells e run
  intro inPayload
  exact e.stateFrame a (subspan (offset := 8) (by omega) inPayload) (slotSpan s i inside)

theorem copy_wrapper_image {base : Addr} {s t : State} (e : Entry base s)
    (run : Copy.ARM64.Serial (callee base) (calleeState base s) t) : HasImage base t.mem := by
  intro i
  obtain ⟨even, exec, bits⟩ := wrapperImage e savedJob i
  have agree : Agree t.mem (savedFrame s savedJob) (site base i.val) 4 := by
    intro a here
    apply copyBufferCells e run
    intro inside
    exact e.stateWrapper a (subspan (offset := 8) (by omega) inside)
      (subspan (offset := 4*i.val) (by have := i.isLt; omega) here)
  exact ⟨even, agree.canExec.trans exec, agree.read32.trans bits⟩

theorem writeLengthRun {base : Addr} {s t : State} (e : Entry base s)
    (run : Copy.ARM64.Serial (callee base) (calleeState base s) t)
    (abi : Copy.ARM64.ABI (calleeState base s) t) (success : t.readReg64 .x0 = 0)
    (perm : ∀ a, t.mem.perm a = (calleeState base s).mem.perm a) :
    let z := ((t.writeReg64 x9 (state s)).writeReg64 x10 (update s)).setMem
      (t.mem.write64 (state s) (update s))
    Retires base ([19,20,21,22].map (wrapperEvent base s)) t (z.setPC (site base 24)) := by
  let a := t.setPC (site base 20)
  let b := ((a.writeReg64 x9 (state s)).writeReg64 x10 (update s)).setPC (site base 21)
  let z := (b.setMem (t.mem.write64 (state s) (update s))).setPC (site base 22)
  have loaded := copy_wrapper_image e run
  have pc : t.pc = site base 19 := abi.1
  have sp : t.sp = frame s := congrArg State.sp abi.2.2.1
  have live := abi.2.1
  have align : a.spAligned = true := (sp_alignment a).mpr (by
    change t.sp.toNat % 16 = 0
    rw [sp]
    exact stackAligned e)
  have start : Step base t a (wrapperEvent base s 19) := by
    apply pureWrapper 19 loaded live pc
    · rfl
    · trivial
    · change (program base).evalInst instructions[19]! t = _
      simp [instructions, Program.evalInst, execInstWithSvc, success,
        a, State.advancePC, State.setPC, pc, site, BitVec.add_assoc]
      exact success
    · change (t.pc, []) = _
      rw [pc]
      rfl
  have r9 : t.mem.canRead (slot s 9) 8 = true :=
    (slot_copy_frame e run 9).canRead.trans (savedRead s savedJob _ _ (e.stackRead 9))
  have r10 : t.mem.canRead (slot s 10) 8 = true :=
    (slot_copy_frame e run 10).canRead.trans (savedRead s savedJob _ _ (e.stackRead 10))
  have w9 : t.mem.read64 (slot s 9) = state s :=
    (slot_copy_frame e run 9).read64.trans (recall_once s [0,1] [10,2,3,4,5,6,7] 9 (by decide))
  have w10 : t.mem.read64 (slot s 10) = update s :=
    (slot_copy_frame e run 10).read64.trans (recall_once s [0,1,9] [2,3,4,5,6,7] 10 (by decide))
  have access9 : a.sp + 72#64 = slot s 9 := by change t.sp + 72#64 = _; rw [sp]; rfl
  have access10 : a.sp + 72#64 + 8#64 = slot s 10 := by
    change t.sp + 72#64 + 8#64 = _
    rw [sp, BitVec.add_assoc]
    rfl
  have load : Step base a b (wrapperEvent base s 20) := by
    have seen : observe a instructions[20]! = wrapperEvent base s 20 := by
      change (a.pc, ([⟨a.sp + 72#64, 8, false⟩, ⟨a.sp + 72#64 + 8#64, 8, false⟩] : List Copy.ARM64.DataAccess)) = _
      rw [access10, access9]
      rfl
    apply wrapperStep (s := a) 20 loaded live rfl
    · change granted a instructions[20]!
      refine ⟨?_, fun _ => align⟩
      intro access member
      rw [seen] at member
      simp only [wrapperEvent, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact r9
      · exact r10
    · change (program base).evalInst instructions[20]! a = _
      have p9 : a.mem.canRead (a.sp + 72#64) 8 = true := by rw [access9]; exact r9
      have p10 : a.mem.canRead (a.sp + 72#64 + 8#64) 8 = true := by rw [access10]; exact r10
      have effect : (program base).evalInst instructions[20]! a =
          ((a.writeReg64 x9 (a.mem.read64 (a.sp + 72#64))).writeReg64 x10
            (a.mem.read64 (a.sp + 72#64 + 8#64))).advancePC := by
        simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
          State.readReg64, checkRegSPAligned, AddrMode.baseReg, align, p9, p10, Memory.readSized,
          State.writeReg, x9, x10]
      rw [effect, access10, access9]
      change _ = b
      simp [a, b, w9, w10, State.setPC, State.advancePC, State.writeReg64, x9, x10,
        site, BitVec.add_assoc]
    · exact seen
  have write : t.mem.canWrite (state s) 8 = true := by
    have eq : t.mem.perm = s.mem.perm := (funext perm).trans (savedPerm s savedJob)
    change (t.mem.allPerm _ (state s) 8) = true
    simpa only [Memory.canWrite, Memory.allPerm, eq, savedPerm] using e.lengthWrite
  have store : Step base b z (wrapperEvent base s 21) := by
    have seen : observe b instructions[21]! = wrapperEvent base s 21 := by
      simp [observe, instructions, evalAddrMode, wrapperEvent, State.readReg64, State.writeReg64,
        State.setPC, RegFile.read, RegFile.write, x9, x10, b, a]
    apply wrapperStep (s := b) 21 loaded live rfl
    · change granted b instructions[21]!
      refine ⟨?_, by simp [stackGrant, instructions, AddrMode.baseReg, x9]⟩
      intro access member
      rw [seen] at member
      simp only [wrapperEvent, List.mem_singleton] at member
      subst access
      exact write
    · change (program base).evalInst instructions[21]! b = _
      change t.mem.canWrite (s.regs.regs 1#5) 8 = true at write
      simp [instructions, Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned,
        checkRegSPAligned, AddrMode.baseReg, evalAddrMode, State.readReg64, State.writeReg64,
        State.setMem, State.setPC, State.advancePC, RegFile.read, RegFile.write, Memory.writeSized,
        b, a, z, x9, x10, write, site, BitVec.add_assoc]
    · exact seen
  have after : HasImage base z.mem := by
    intro i
    obtain ⟨even, exec, bits⟩ := loaded i
    have agree : Agree z.mem t.mem (site base i.val) 4 := by
      apply Agree.write64 (fun _ _ => rfl)
      intro addr code stateWord
      obtain ⟨n, bound, atAddr⟩ := stateWord
      exact e.stateWrapper addr ⟨n, Nat.lt_of_lt_of_le bound (Nat.le_add_right _ _), atAddr⟩
        (subspan (offset := 4*i.val) (by have := i.isLt; omega) code)
    exact ⟨even, agree.canExec.trans exec, agree.read32.trans bits⟩
  have jump : Step base z (z.setPC (site base 24)) (wrapperEvent base s 22) := by
    apply pureWrapper (s := z) 22 after live rfl
    · rfl
    · trivial
    · change z.setPC (z.pc + 8#64) = _
      simp [z, site, State.setPC, BitVec.add_assoc]
    · rfl
  exact .next start (.next load (.next store (.next jump (.done _))))

end Libp2p.OutDrop.ARM64
