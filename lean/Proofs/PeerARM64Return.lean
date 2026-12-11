import Proofs.PeerARM64Select

namespace Libp2p.Peer.ARM64

open Arm64
open Handle.ARM64 (load store write)
open MplexHeader (Span Disjoint subspan)
open MplexHeader.ARM64 (sp_alignment)
open MplexHeader.ARM64.Memory (Agree write64_canRead)

variable [placement : Placement]

theorem preserve_wrapper {base : Val} {s : State} {extent : Nat} {g : Geometry}
    (entry : Entry base s extent g) : HasImage base (finalMemory s g) := by
  intro i
  obtain ⟨aligned, executable, code⟩ := leaf_wrapper entry i
  have apart : Disjoint (site base i) 4 (output s) 8 := by
    intro a instruction out
    apply entry.outputWrapper a out
    exact subspan (offset := 4 * i.val) (by have := i.isLt; omega) instruction
  have h : Agree (finalMemory s g) (leafMemory s g) (site base i) 4 :=
    Agree.write64 (fun _ _ => rfl) apart
  exact ⟨aligned, h.canExec.trans executable, h.read32.trans code⟩

omit placement in
private theorem returnWord {s : State} {g : Geometry}
    (apart : Disjoint (output s) 8 (frame s) 80) (i : StackWord) (savedBeforeCall : i ≠ 7) :
    (finalMemory s g).read64 (slot s i) = saved s i := by
  have sep : Disjoint (slot s i) 8 (output s) 8 := by
    intro a word out
    exact apart a out (subspan (offset := 8 * i.val) (by have := i.isLt; omega) word)
  have h : Agree (finalMemory s g) (leafMemory s g) (slot s i) 8 :=
    Agree.write64 (fun _ _ => rfl) sep
  exact h.read64.trans (cached s g i savedBeforeCall)

omit placement in
private theorem frame_restore (s : State) : frame s + 80#64 = s.sp := by
  change s.sp + 18446744073709551536#64 + 80#64 = s.sp
  rw [BitVec.add_assoc]
  exact BitVec.add_zero _

def restored (base : Val) (s t : State) : State :=
  (((t.writeReg64 .sp s.sp).writeReg64 .x29 (s.readReg64 .x29)).writeReg64 .lr
    (s.readReg64 .lr)).setPC (site base 23)

omit placement in
private theorem restore_read_regs (base : Val) (s t : State) :
    (restored base s t).readReg64 .x29 = s.readReg64 .x29 ∧
      (restored base s t).readReg64 .lr = s.readReg64 .lr ∧
      (restored base s t).readReg64 .x0 = t.readReg64 .x0 :=
  ⟨rfl, rfl, rfl⟩

set_option linter.unusedSimpArgs false in
theorem restore_return (base : Val) (s : State) (aligned : s.spAligned = true)
    (r0 : s.mem.canRead s.sp 8 = true) (r1 : s.mem.canRead (s.sp + 8#64) 8 = true) :
    (program base).evalInst instructions[22]! s =
      (((s.writeReg64 .sp (s.sp + 80)).writeReg64 .x29 (s.mem.read64 s.sp)).writeReg64 .lr
        (s.mem.read64 (s.sp + 8))).advancePC := by
  simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, aligned, r0, r1, Memory.readSized,
    State.writeReg]

theorem ret (base : Val) (s : State) :
    (program base).evalInst instructions[23]! s = s.setPC (s.readReg64 .lr) := rfl

set_option maxRecDepth 12000 in
set_option linter.unusedSimpArgs false in
theorem return_steps {base : Val} {s : State} {extent : Nat} {g : Geometry}
    (entry : Entry base s extent g) {t : State}
    (pc : t.pc = site base 22) (sp : t.sp = frame s) (status : t.status = s.status)
    (mem : t.mem = finalMemory s g) :
    Retires base [(site base 22, [(slot s 0, 8, false), (slot s 1, 8, false)]), (site base 23, [])] t ((restored base s t).setPC (s.readReg64 .lr)) := by
  let u := restored base s t
  have w0 : slot s 0 = frame s := by
    change frame s + 0#64 = frame s
    exact BitVec.add_zero _
  have w1 : slot s 1 = frame s + 8#64 := rfl
  have readable (i : StackWord) : t.mem.canRead (slot s i) 8 = true := by
    rw [mem]
    exact write64_canRead (leafMemory s g) (output s) (slot s i) (result s g) 8
      (leaf_canRead s g _ _ (entry.stackRead i))
  have r0 : t.mem.canRead t.sp 8 = true := by rw [sp, ← w0]; exact readable 0
  have r1 : t.mem.canRead (t.sp + 8#64) 8 = true := by rw [sp, ← w1]; exact readable 1
  have v0 : t.mem.read64 t.sp = s.readReg64 .x29 := by
    rw [sp, ← w0, mem, returnWord entry.outputFrame _ (by decide)]
    rfl
  have v1 : t.mem.read64 (t.sp + 8#64) = s.readReg64 .lr := by
    rw [sp, ← w1, mem, returnWord entry.outputFrame _ (by decide)]
    rfl
  have align : t.spAligned = true := by
    apply (sp_alignment t).mpr
    rw [sp]
    exact sp_ok entry
  have loaded : HasImage base t.mem := mem ▸ preserve_wrapper entry
  have live : t.status = .Running := status.trans entry.running
  have stepRestore : Step base t u (site base 22, [(slot s 0, 8, false), (slot s 1, 8, false)]) := by
    refine retireAt 22 loaded live pc ?_ ?_ ?_
    · refine ⟨?_, fun _ => align⟩
      intro a n w inside
      change (a,n,w) ∈ [(t.sp, 8, false), (t.sp + 8#64, 8, false)] at inside
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at inside
      rcases inside with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact r0
      · exact r1
    · change (program base).evalInst instructions[22]! t = _
      rw [restore_return base t align r0 r1]
      let recovered := (t.writeReg64 .sp (t.sp + 80#64)).writeReg64 .x29 (t.mem.read64 t.sp)
      change (recovered.writeReg64 .lr (t.mem.read64 (t.sp + 8#64))).setPC (t.pc + 4#64) = _
      dsimp only [recovered]
      rw [v0, v1, sp, frame_restore, pc]
      have next : site base 22 + 4#64 = site base 23 := by
        unfold site
        rw [BitVec.add_assoc]
        rfl
      rw [next]
      rfl
    · change (t.pc, [(t.sp, 8, false), (t.sp + 8#64, 8, false)]) = _
      rw [pc, sp, w0, w1]
  have stepReturn : Step base u (u.setPC (s.readReg64 .lr)) (site base 23, []) := by
    refine retireAt 23 loaded live rfl ?_ ?_ rfl
    · exact ⟨fun _ _ _ impossible => (List.not_mem_nil impossible).elim, trivial⟩
    · change (program base).evalInst instructions[23]! u = _
      rw [ret, (restore_read_regs base s t).2.1]
  exact .next stepRestore (.next stepReturn (.done _))

private abbrev x9 : Reg := .gpr 9

def stored (base : Val) (s t : State) (g : Geometry) : State :=
  (((t.writeReg64 x9 (output s)).setMem (finalMemory s g)).writeReg64 .x0 0)
    |>.setPC (site base 22)

theorem store_steps {base : Val} {s u : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) (pc : u.pc = site base 19) (sp : u.sp = frame s)
    (live : u.status = .Running) (mem : u.mem = leafMemory s g)
    (accepted : u.readReg64 .x0 = result s g) :
    Retires base [(site base 19, [(slot s 6, 8, false)]),
        (site base 20, [(output s, 8, true)]), (site base 21, [])]
      u (stored base s u g) := by
  let a := (u.writeReg64 x9 (output s)).setPC (site base 20)
  let b := (a.setMem (finalMemory s g)).setPC (site base 21)
  have aligned : u.spAligned = true := (sp_alignment _).mpr (sp ▸ sp_ok e)
  have image : HasImage base u.mem := mem ▸ leaf_wrapper e
  have address : u.sp + 48#64 = slot s 6 := by rw [sp]; rfl
  have readOut : u.mem.canRead (u.sp + 48#64) 8 = true := by
    rw [mem, address]
    exact leaf_canRead s g _ _ (e.stackRead 6)
  have a_step : Step base u a (site base 19, [(slot s 6, 8, false)]) := by
    refine retireAt 19 image live pc ?_ ?_ ?_
    · refine ⟨?_, fun _ => aligned⟩
      intro p n w member
      change (p,n,w) ∈ [(u.sp + 48#64, 8, false)] at member
      simp only [List.mem_singleton, Prod.mk.injEq] at member
      rcases member with ⟨rfl,rfl,rfl⟩
      exact readOut
    · change (program base).evalInst instructions[19]! u = a
      rw [loadOutput base u aligned readOut]
      change (u.writeReg64 x9 (u.mem.read64 (u.sp + 48#64))).setPC (u.pc + 4#64) = a
      rw [address, mem, cached s g 6 (by decide), pc, nextSite]
      rfl
    · change (u.pc, [(u.sp + 48#64, 8, false)]) = _
      rw [pc, address]
  have writeOut : a.mem.canWrite (output s) 8 = true := by
    change u.mem.canWrite (output s) 8 = true
    rw [mem, leaf_canWrite]
    exact e.outputWrite
  have b_step : Step base a b (site base 20, [(output s, 8, true)]) := by
    refine retireAt 20 image live rfl ?_ ?_ ?_
    · refine ⟨?_, fun _ => aligned⟩
      intro p n w member
      change (p,n,w) ∈ [(output s + 0#64, 8, true)] at member
      simp only [BitVec.add_zero, List.mem_singleton, Prod.mk.injEq] at member
      rcases member with ⟨rfl,rfl,rfl⟩
      exact writeOut
    · change (program base).evalInst (.str .X64 .x0 (.Offset x9 0)) a = b
      have effect : (program base).evalInst (.str .X64 .x0 (.Offset x9 0)) a =
          store a (output s) (u.readReg64 .x0) := by
        have writeGrant : a.mem.canWrite (a.readReg64 x9) 8 = true := writeOut
        simp [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned,
          checkRegSPAligned, AddrMode.baseReg, evalAddrMode, writeGrant,
          store, Memory.writeSized]
        rfl
      rw [effect, accepted]
      change (a.setMem (u.mem.write64 (output s) (result s g))).setPC
        (site base 20 + 4#64) = b
      rw [mem, nextSite]
      rfl
    · change (site base 20, [(output s + 0#64, 8, true)]) = _
      rw [BitVec.add_zero]
  have loaded : HasImage base b.mem := preserve_wrapper e
  have c_step : Step base b (stored base s u g) (site base 21, []) := by
    refine retireAt 21 loaded live rfl
      ⟨fun _ _ _ impossible => (List.not_mem_nil impossible).elim, trivial⟩ ?_ rfl
    have zero : (program base).evalInst
        (.logicalShift .W64 .ORR .x0 .xzr .xzr .LSL 0) b = write b .x0 0 := by
      simp [Program.evalInst, execInstWithSvc, execLogicalShift, write,
        State.readReg, State.readReg64, State.writeReg, evalLogical, shiftVal, shift64]
    change (program base).evalInst (.logicalShift .W64 .ORR .x0 .xzr .xzr .LSL 0) b = _
    rw [zero]
    change (b.writeReg64 .x0 0).setPC (site base 21 + 4#64) = _
    rw [nextSite]
    rfl
  exact .next a_step (.next b_step (.next c_step (.done _)))

def finalState (base : Val) (s : State) (g : Geometry) : State :=
  let leaf := Slot.ARM64.finalState (ready base s) (slotTable g)
  let gated := selected base s leaf g
  (restored base s (stored base s gated g)).setPC (s.readReg64 .lr)

set_option maxRecDepth 12000 in
theorem serial {base : Val} {s : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) :
    let t := finalState base s g
    Retires base (fullTrace base s g) s t ∧ t.mem = finalMemory s g ∧
      t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧ t.readReg64 .x0 = 0 ∧
      t.readReg64 .x29 = s.readReg64 .x29 ∧ t.readReg64 .lr = s.readReg64 .lr := by
  let leaf := Slot.ARM64.finalState (ready base s) (slotTable g)
  let gated := selected base s leaf g
  let finish := stored base s gated g
  obtain ⟨run, pc, sp, status, _, memory⟩ := called e
  have live := status.trans e.running
  have gate := gate_steps e pc sp live memory
  have gatedFacts : gated.pc = site base 19 ∧ gated.sp = frame s ∧
      gated.status = .Running ∧ gated.mem = leafMemory s g ∧
      gated.readReg64 .x0 = result s g := by
    by_cases absent : rawResult s g = 0
    · have rejected := rejected_result e.valid absent
      exact ⟨by simp only [gated, selected, if_pos absent]; rfl,
        by simpa only [gated, selected, if_pos absent] using sp,
        by simpa only [gated, selected, if_pos absent] using live,
        by simpa only [gated, selected, if_pos absent] using memory,
        by simp only [gated, selected, if_pos absent, rejected]; rfl⟩
    · exact ⟨by simp only [gated, selected, if_neg absent]; rfl,
        by simpa only [gated, selected, if_neg absent] using sp,
        by simpa only [gated, selected, if_neg absent] using live,
        by simpa only [gated, selected, if_neg absent] using memory,
        by simp only [gated, selected, if_neg absent]; rfl⟩
  obtain ⟨gatePC, gateSP, gateLive, gateMem, gateValue⟩ := gatedFacts
  have outputSteps := store_steps e gatePC gateSP gateLive gateMem gateValue
  have tailSteps := return_steps e (t := finish) rfl gateSP (gateLive.trans e.running.symm) rfl
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have path := append (append run gate) (append outputSteps tailSteps)
  unfold fullTrace returnTrace
  simpa only [List.append_assoc] using path

end Libp2p.Peer.ARM64
