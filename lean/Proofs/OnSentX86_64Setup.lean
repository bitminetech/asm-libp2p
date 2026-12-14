import Requirements.OnSentX86_64
import Proofs.ConnX86_64Steps
import Proofs.ConnHandleX86_64Steps

namespace Libp2p.OnSent.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

theorem lowerFrame (s : Cpu) : extentStack s + 72#64 = frame s := by
  simp only [extentStack, frame, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem stack_frame (s : Cpu) : extentStack s + 64#64 = stack s := by
  simp only [extentStack, stack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem word_address (s : Cpu) (i : Nat) :
    stackWord s i = extentStack s + BitVec.ofNat 64 (72+i) := by
  rw [stackWord, ← lowerFrame, BitVec.add_assoc, BitVec.ofNat_add]

theorem image_agree {base : Val} {m n : Mem} (agreement : Agree m n base image.length)
    (loaded : HasImage base n) : HasImage base m := by
  unfold HasImage memoryImage at *
  rw [← loaded]
  apply List.map_congr_left
  intro i member
  exact congrArg UInt8.ofBitVec (agreement _ ⟨i, List.mem_range.mp member, rfl⟩)

theorem wrapper_step {base : Val} {s t : Cpu} {event : Event} (i : Fin 22)
    (loaded : HasImage base s.mem) (running : s.ms = none) (pc : s.rip = site base i.val)
    (effect : step instructions[i.val]! s = t)
    (obs : Conn.X86_64.observation s instructions[i.val]! = event) :
    Step base s t event := by
  subst t event
  exact .caller i running pc (fetch_site base s i loaded pc)

def setupFrom (base : Val) (s first : Cpu) (i : Nat) : Cpu :=
  if i = 0 then s else if i = 6 then calleeEntryState base s else
  let m := if 2 ≤ i then first.mem.writeSize .q (stackWord s 32) s.regs.rdi else first.mem
  let m := if 3 ≤ i then m.writeSize .q (stackWord s 40) s.regs.rsi else m
  let regs := if 4 ≤ i then first.regs.set .rsi (s.regs.rsi + 16#64) else first.regs
  let regs := if 5 ≤ i then regs.set .rdx (stackWord s 48) else regs
  { first with rip := site base i, regs, mem := m }

def setupState (base : Val) (s : Cpu) (i : Nat) : Cpu :=
  setupFrom base s (step instructions[0]! s) i

private theorem first_facts (s : Cpu) (running : s.ms = none) :
    let a := step instructions[0]! s
    a.regs = {s.regs with rsp := frame s} ∧ a.mem = s.mem ∧ a.rip = s.rip + 4 ∧ a.ms = none :=
  ConnHandle.X86_64.subtract s running

private theorem code_with_store {base : Val} {s : Cpu} {m : Mem} (loaded : HasImage base m)
    (sep : Disjoint base image.length (extentStack s) 136) (i : Nat) (fits : 72+i+8 ≤ 136)
    (value : Val) : HasImage base (m.writeSize .q (stackWord s i) value) := by
  apply image_agree (Agree.writeWord (fun _ _ => rfl) ?_) loaded
  rw [word_address]
  exact fun p code stack => sep p code (subspan fits stack)

theorem prefix_run {base : Val} {s : Cpu} {extent : Nat} {g : Conn.Geometry}
    (e : Entry base s extent g) : Retires base (setupTrace base s) s (calleeEntryState base s) := by
  generalize original : step instructions[0]! s = a
  have ha : a.regs = {s.regs with rsp := frame s} ∧ a.mem = s.mem ∧
      a.rip = s.rip + 4 ∧ a.ms = none := original ▸ first_facts s e.running
  have initial : step ⟨.bin .sub .q (.reg .rsp) (.imm 56#64), 4⟩ s = a := original
  have setState (i : Nat) : setupState base s i = setupFrom base s a i := by
    unfold setupState
    rw [original]
  have root : a.regs.rdi = s.regs.rdi := by rw [ha.1]
  have event : a.regs.rsi = s.regs.rsi := by rw [ha.1]
  have sp : a.regs.rsp = frame s := by rw [ha.1]
  have live0 : (setupState base s 1).ms = none := by rw [setState]; exact ha.2.2.2
  have live2 : (setupState base s 2).ms = none := live0
  have live3 : (setupState base s 3).ms = none := live0
  have live4 : (setupState base s 4).ms = none := live0
  have live5 : (setupState base s 5).ms = none := live0
  have image1 : HasImage base (setupState base s 1).mem := by
    rw [setState]
    exact ha.2.1.symm ▸ e.wrapper
  have image2 : HasImage base (setupState base s 2).mem :=
    code_with_store image1 e.wrapperFrame 32 (by decide) s.regs.rdi
  have image3 : HasImage base (setupState base s 3).mem :=
    code_with_store image2 e.wrapperFrame 40 (by decide) s.regs.rsi
  have rp : s.rip = site base 0 := by simpa [site, offsets] using e.entryPC
  have p0 : Step base s (setupState base s 1) (site base 0, []) := by
    refine wrapper_step 0 e.wrapper e.running rp ?_ ?_
    · change step instructions[0]! s = setupState base s 1
      rw [setState, original]
      change a = {a with rip := site base 1}
      have pc : a.rip = site base 1 := by rw [ha.2.2.1, e.entryPC]; rfl
      exact (by cases a; simp_all only : {a with rip := a.rip} = a).symm.trans
        (congrArg (fun pc => {a with rip := pc}) pc)
    · change (s.rip, []) = _
      rw [rp]
  have fullMask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  have p1 : Step base (setupState base s 1) (setupState base s 2)
      (site base 1, [(true, stackWord s 32, 8)]) := by
    let t := setupState base s 1
    change Step base t _ _
    have old : t = setupFrom base s a 1 := setState 1
    have lit : t.ms = none := live0
    refine wrapper_step 1 image1 live0 rfl ?_ ?_
    · change step ⟨.mov .q (.mem {base := some .rsp, disp := 32#64}) (.reg .rdi), 5⟩ t = _
      rw [old, setState]
      have ready : (setupFrom base s a 1).ms = none := ha.2.2.2
      simp [step, Cpu.stopped, Op.lockIllegal, ready, wellFormed2, Operand.isMem,
        Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setRip, Ea.addr, Ea.offset,
        Regs.get, Value.trunc, Size.mask, fullMask, ha.2.2.2, setupFrom, initial, ha.1, root, sp, stackWord, site, offsets, BitVec.add_assoc]
    · change Conn.X86_64.observation t instructions[1]! = _
      rw [old]
      simp [Conn.X86_64.observation, Slot.X86_64.observation, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, instructions, sites, Ea.addr, Ea.offset, Regs.get, setupFrom, initial, ha.1, sp, stackWord]
  have p2 : Step base (setupState base s 2) (setupState base s 3)
      (site base 2, [(true, stackWord s 40, 8)]) := by
    let t := setupState base s 2
    change Step base t _ _
    have old : t = setupFrom base s a 2 := setState 2
    have lit : t.ms = none := live2
    refine wrapper_step 2 image2 live2 rfl ?_ ?_
    · change step ⟨.mov .q (.mem {base := some .rsp, disp := 40#64}) (.reg .rsi), 5⟩ t = _
      rw [old, setState]
      have ready : (setupFrom base s a 2).ms = none := ha.2.2.2
      simp [step, Cpu.stopped, Op.lockIllegal, ready, wellFormed2, Operand.isMem,
        Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setRip, Ea.addr, Ea.offset,
        Regs.get, Value.trunc, Size.mask, fullMask, ha.2.2.2, setupFrom, initial, ha.1, event, sp, stackWord, site, offsets, BitVec.add_assoc]
    · change Conn.X86_64.observation t instructions[2]! = _
      rw [old]
      simp [Conn.X86_64.observation, Slot.X86_64.observation, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, instructions, sites, Ea.addr, Ea.offset, Regs.get, setupFrom, initial, ha.1, sp, stackWord]
  have p3 : Step base (setupState base s 3) (setupState base s 4) (site base 3, []) := by
    let t := setupState base s 3
    change Step base t _ _
    have old : t = setupFrom base s a 3 := setState 3
    have lit : t.ms = none := live3
    refine wrapper_step 3 image3 live3 rfl ?_ rfl
    change step ⟨.lea .q .rsi {base := some .rsi, disp := 16#64}, 4⟩ t = _
    rw [old, setState]
    have ready : (setupFrom base s a 3).ms = none := ha.2.2.2
    simp [step, Cpu.stopped, Op.lockIllegal, ready, ha.2.2.2, Cpu.setReg, Cpu.setRip, Ea.offset, Regs.get,
      setupFrom, initial, ha.1, event, site, offsets,
      Value.writeView, BitVec.add_assoc]
  have p4 : Step base (setupState base s 4) (setupState base s 5) (site base 4, []) := by
    let t := setupState base s 4
    change Step base t _ _
    have old : t = setupFrom base s a 4 := setState 4
    have lit : t.ms = none := live4
    refine wrapper_step 4 image3 live4 rfl ?_ rfl
    change step ⟨.lea .q .rdx {base := some .rsp, disp := 48#64}, 5⟩ t = _
    rw [old, setState]
    have ready : (setupFrom base s a 4).ms = none := ha.2.2.2
    simp [step, Cpu.stopped, Op.lockIllegal, ready, ha.2.2.2, Cpu.setReg, Cpu.setRip, Ea.offset, Regs.set, Regs.get,
      setupFrom, initial, ha.1, sp, site, offsets,
      stackWord, Value.writeView, BitVec.add_assoc]
  have p5 : Step base (setupState base s 5) (calleeEntryState base s)
      (site base 5, [(true, stack s, 8)]) := by
    let t := setupState base s 5
    change Step base t _ _
    have old : t = setupFrom base s a 5 := setState 5
    have lit : t.ms = none := live5
    have alignPC : t.rip + 5#64 = site base 6 := by
      change site base 5 + 5#64 = site base 6
      simp [site, offsets, BitVec.add_assoc]
    have toConn : t.rip + 5#64 + (-27596#64) = conn base := by
      rw [alignPC]
      exact call_edge base
    have allowed : canonical (t.rip + 5#64 + (-27596#64)) = true := toConn.symm ▸ e.connPC
    have pushed : t.regs.rsp - 8#64 = stack s := by
      rw [old]
      change a.regs.rsp - 8#64 = stack s
      rw [sp]
      simp only [frame, stack, BitVec.sub_sub]
      rfl
    refine wrapper_step 5 image3 live5 rfl ?_ ?_
    · change step ⟨.call (.rel (-27596#64)), 5⟩ t = _
      rw [old]
      rw [old] at allowed toConn pushed alignPC
      unfold calleeEntryState
      rw [original]
      have ready : (setupFrom base s a 5).ms = none := ha.2.2.2
      rw [alignPC] at allowed toConn
      change canonical (site base 6 + 18446744073709524020#64) = true at allowed
      change site base 6 + 18446744073709524020#64 = conn base at toConn
      simp only [step, Cpu.stopped, ready, Option.isSome_none, Bool.false_eq_true,
        Op.lockIllegal, if_false, Cpu.setRip, alignPC, toConn, e.connPC, if_true]
      simp [Cpu.push, Cpu.getReg, Cpu.setReg, Cpu.writeMem, setupFrom, frame, stackWord,
        stack, spills, ha.1, ha.2.1, Regs.set, Regs.get, site, offsets, BitVec.add_assoc,
        BitVec.sub_sub]
      have destination : base + 18446744073709524048#64 = conn base := by
        unfold conn
        simp only [BitVec.sub_eq_add_neg]
        congr 1
      rw [destination, if_pos e.connPC]
    · change (site base 5, [(true, t.regs.rsp - 8#64, 8)]) = _
      rw [pushed]
  exact .next p0 (.next p1 (.next p2 (.next p3 (.next p4 (.next p5 (.done _))))))

end Libp2p.OnSent.X86_64
