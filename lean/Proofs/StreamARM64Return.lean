import Proofs.StreamARM64Call

namespace Libp2p.Stream.ARM64

open Arm64
open MplexHeader (Span Disjoint subspan)
open MplexHeader.ARM64 (sp_alignment)
open MplexHeader.ARM64.Memory (Agree write64_canRead)

variable [placement : Placement]

theorem preserve_wrapper {base : Val} {s : State} {extent : Nat} {g : Geometry}
    (entry : Entry base s extent g) : HasImage base (finalMemory s g) := by
  intro i
  obtain ⟨aligned, executable, code⟩ := spent_loaded entry 5 i
  have apart : Disjoint (site base i) 4 (output s) 8 := by
    intro a instruction out
    apply entry.outputWrapper a out
    exact subspan (offset := 4 * i.val) (by have := i.isLt; omega) instruction
  have h : Agree (finalMemory s g) (spent s 5) (site base i) 4 :=
    Agree.write64 (fun _ _ => rfl) apart
  exact ⟨aligned, h.canExec.trans executable, h.read32.trans code⟩

omit placement in
private theorem returnWord {s : State} {g : Geometry}
    (apart : Disjoint (output s) 8 (frame s) 48) (i : StackWord) :
    (finalMemory s g).read64 (slot s i) = saved s i := by
  have sep : Disjoint (slot s i) 8 (output s) 8 := by
    intro a word out
    exact apart a out (subspan (offset := 8 * i.val) (by have := i.isLt; omega) word)
  have h : Agree (finalMemory s g) (spent s 5) (slot s i) 8 :=
    Agree.write64 (fun _ _ => rfl) sep
  exact h.read64.trans (spent_word s i)

omit placement in
private theorem frame_restore (s : State) : frame s + 48#64 = s.sp := by
  change s.sp + 18446744073709551568#64 + 48#64 = s.sp
  rw [BitVec.add_assoc]
  exact BitVec.add_zero _

def restored (base : Val) (s t : State) : State :=
  (((t.writeReg64 .sp s.sp).writeReg64 .x29 (s.readReg64 .x29)).writeReg64 .lr
    (s.readReg64 .lr)).setPC (site base 12)

omit placement in
private theorem restore_read_regs (base : Val) (s t : State) :
    (restored base s t).readReg64 .x29 = s.readReg64 .x29 ∧
      (restored base s t).readReg64 .lr = s.readReg64 .lr ∧
      (restored base s t).readReg64 .x0 = t.readReg64 .x0 :=
  ⟨rfl, rfl, rfl⟩

set_option linter.unusedSimpArgs false in
theorem restore_return (base : Val) (s : State) (aligned : s.spAligned = true)
    (r0 : s.mem.canRead s.sp 8 = true) (r1 : s.mem.canRead (s.sp + 8#64) 8 = true) :
    (program base).evalInst instructions[11]! s =
      (((s.writeReg64 .sp (s.sp + 48)).writeReg64 .x29 (s.mem.read64 s.sp)).writeReg64 .lr
        (s.mem.read64 (s.sp + 8))).advancePC := by
  simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, aligned, r0, r1, Memory.readSized,
    State.writeReg]

theorem ret (base : Val) (s : State) :
    (program base).evalInst instructions[12]! s = s.setPC (s.readReg64 .lr) := rfl

set_option maxRecDepth 12000 in
set_option linter.unusedSimpArgs false in
theorem return_steps {base : Val} {s : State} {extent : Nat} {g : Geometry}
    (entry : Entry base s extent g) {t : State}
    (pc : t.pc = site base 11) (sp : t.sp = frame s) (status : t.status = s.status)
    (mem : t.mem = finalMemory s g) :
    Retires base (returnTrace base s) t ((restored base s t).setPC (s.readReg64 .lr)) := by
  let u := restored base s t
  have w0 : slot s 0 = frame s := by
    change frame s + 0#64 = frame s
    exact BitVec.add_zero _
  have w1 : slot s 1 = frame s + 8#64 := rfl
  have readable (i : StackWord) : t.mem.canRead (slot s i) 8 = true := by
    rw [mem]
    exact write64_canRead (spent s 5) (output s) (slot s i) (result s g) 8
      (spent_canRead s 5 _ _ (entry.stackRead i))
  have r0 : t.mem.canRead t.sp 8 = true := by rw [sp, ← w0]; exact readable 0
  have r1 : t.mem.canRead (t.sp + 8#64) 8 = true := by rw [sp, ← w1]; exact readable 1
  have v0 : t.mem.read64 t.sp = s.readReg64 .x29 := by
    rw [sp, ← w0, mem, returnWord entry.outputFrame]
    rfl
  have v1 : t.mem.read64 (t.sp + 8#64) = s.readReg64 .lr := by
    rw [sp, ← w1, mem, returnWord entry.outputFrame]
    rfl
  have align : t.spAligned = true := by
    apply (sp_alignment t).mpr
    rw [sp]
    exact ConnHandle.ARM64.stack_aligned s entry.alignedStack
  have loaded : HasImage base t.mem := mem ▸ preserve_wrapper entry
  have live : t.status = .Running := status.trans entry.running
  have stepRestore : Step base t u (site base 11, [(slot s 0, 8, false), (slot s 1, 8, false)]) := by
    refine retireAt 11 loaded live pc ?_ ?_ ?_
    · refine ⟨?_, fun _ => align⟩
      intro a n w inside
      change (a,n,w) ∈ [(t.sp, 8, false), (t.sp + 8#64, 8, false)] at inside
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at inside
      rcases inside with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact r0
      · exact r1
    · change (program base).evalInst instructions[11]! t = _
      rw [restore_return base t align r0 r1]
      let recovered := (t.writeReg64 .sp (t.sp + 48#64)).writeReg64 .x29 (t.mem.read64 t.sp)
      change (recovered.writeReg64 .lr (t.mem.read64 (t.sp + 8#64))).setPC (t.pc + 4#64) = _
      dsimp only [recovered]
      rw [v0, v1, sp, frame_restore, pc]
      have next : site base 11 + 4#64 = site base 12 := by
        unfold site
        rw [BitVec.add_assoc]
        rfl
      rw [next]
      rfl
    · change (t.pc, [(t.sp, 8, false), (t.sp + 8#64, 8, false)]) = _
      rw [pc, sp, w0, w1]
  have stepReturn : Step base u (u.setPC (s.readReg64 .lr)) (site base 12, []) := by
    refine retireAt 12 loaded live rfl ?_ ?_ rfl
    · exact ⟨fun _ _ _ impossible => (List.not_mem_nil impossible).elim, trivial⟩
    · change (program base).evalInst instructions[12]! u = _
      rw [ret, (restore_read_regs base s t).2.1]
  exact .next stepRestore (.next stepReturn (.done _))

omit placement in
private theorem returned_read_regs (base : Val) (s t : State) :
    ((restored base s t).setPC (s.readReg64 .lr)).readReg64 .x29 = s.readReg64 .x29 ∧
      ((restored base s t).setPC (s.readReg64 .lr)).readReg64 .lr = s.readReg64 .lr ∧
      ((restored base s t).setPC (s.readReg64 .lr)).readReg64 .x0 = t.readReg64 .x0 :=
  ⟨rfl, rfl, rfl⟩

def finalState (base : Val) (s : State) (g : Geometry) : State :=
  (restored base s (Slot.ARM64.finalState (ready base s) (slotTable g))).setPC (s.readReg64 .lr)

set_option maxRecDepth 12000 in
theorem serial {base : Val} {s : State} {extent : Nat} {g : Geometry}
    (entry : Entry base s extent g) :
    let t := finalState base s g
    Retires base (fullTrace base s g) s t ∧ t.mem = finalMemory s g ∧
      t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧ t.readReg64 .x0 = 0 ∧
      t.readReg64 .x29 = s.readReg64 .x29 ∧ t.readReg64 .lr = s.readReg64 .lr := by
  let mid := Slot.ARM64.finalState (ready base s) (slotTable g)
  obtain ⟨run, pc, sp, live, status, mem⟩ := called entry
  have finish := return_steps entry pc sp live mem
  refine ⟨?_, mem, rfl, rfl, ?_, ?_, ?_⟩
  · unfold fullTrace
    rw [← List.append_assoc]
    exact append run finish
  · exact (returned_read_regs base s mid).2.2.trans status
  · exact (returned_read_regs base s mid).1
  · exact (returned_read_regs base s mid).2.1

end Libp2p.Stream.ARM64
