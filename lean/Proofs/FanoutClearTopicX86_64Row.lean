import Proofs.FanoutClearTopicX86_64Leaf

namespace Libp2p.FanoutClearTopic.X86_64

open X86
open MplexHeader (Span Disjoint)
open MplexHeader.X86_64.Memory (Agree)
open QClose.X86_64 (load_word)

set_option maxRecDepth 12000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

structure Returned (base : Val) (s t u : Cpu) (n : Nat) : Prop where
  rip : u.rip = site base 18
  stack : u.regs.rsp = slot s 1
  running : u.ms = none
  memory : u.mem = scratch base s t.mem n
  state : u.regs.rbx = (input s).state
  topicAddr : u.regs.rbp = address (input s).state (input s).topicOffset
  index : u.regs.r12 = BitVec.ofNat 64 n
  topic : u.regs.r13 = BitVec.ofNat 64 (input s).topic

theorem returnFromLeaf {base : Val} {s t : Cpu} {n : Nat} (e : Entry base s)
    (h : Header base s t n) (valid : n < (input s).peers) :
    ∃ u, Retires base (nestedTrace base s) (leafEntry base s t n) u ∧ Returned base s t u n := by
  obtain ⟨u, run, pc, stack, live, memory, registers, _, _⟩ := invokeLeaf e h valid
  exact ⟨u, run, ⟨pc,stack,live,memory,
    (registers .rbx (by simp)).trans h.state,
    (registers .rbp (by simp)).trans h.topicAddress,
    (registers .r12 (by simp)).trans h.peerIndex,
    (registers .r13 (by simp)).trans h.topicIndex⟩⟩

theorem returnedImage {base : Val} {s t u : Cpu} {n : Nat} (e : Entry base s)
    (h : Header base s t n) (r : Returned base s t u n) : HasImage base u.mem := by
  rw [r.memory]
  exact stackImage (scratchFrame base s t.mem n (fun a code frame => e.frameCode a frame code)) (loopImage e h)

theorem returnedFrame {base : Val} {s t u : Cpu} {n : Nat} (e : Entry base s)
    (h : Header base s t n) (r : Returned base s t u n) :
    Agree u.mem (writeWords (saveR13 s).mem (stateWrites s n)) (input s).state (input s).bytes := by
  have apart : Disjoint (input s).state (input s).bytes (frame s) 72 :=
    fun a node frame => e.frameState a frame node
  rw [r.memory]
  exact Agree.trans (scratchFrame base s t.mem n apart) (Agree.trans (fun a _ => h.memory a) (activeFrame base s n apart))

theorem returnedFlags {base : Val} {s t u : Cpu} {n : Nat} (e : Entry base s)
    (h : Header base s t n) (r : Returned base s t u n) (valid : n < (input s).peers) :
    u.mem.readSize .q ((input s).flagsAddress n) = (input s).flags n :=
  (Agree.readWord (Agree.subspan (returnedFrame e h r) (flagsFits e.geometry valid))).trans
    (nthRowAtStep e.geometry _ valid (savedFrame s (fun a node frame => e.frameState a frame node)))

theorem returnedCount {base : Val} {s t u : Cpu} {n : Nat} (e : Entry base s)
    (h : Header base s t n) (r : Returned base s t u n) :
    u.mem.readSize .q (input s).countAddress = BitVec.ofNat 64 ((input s).remaining n) :=
  (Agree.readWord (Agree.subspan (returnedFrame e h r) (countFits e.geometry))).trans
    (countAtStep e.geometry _ (savedFrame s (fun a node frame => e.frameState a frame node)) h.bound)

def offsetLoaded (base : Val) (s u : Cpu) (n : Nat) : Cpu :=
  (u.setReg .q .rax (BitVec.ofNat 64 ((input s).flagsOffset n))).setRip (site base 19)

def rowSelected (base : Val) (s u : Cpu) (n : Nat) : Cpu :=
  step instructions[19]! (offsetLoaded base s u n)

def flagsLoaded (base : Val) (s u : Cpu) (n : Nat) : Cpu :=
  ((rowSelected base s u n).setReg .q .rcx ((input s).flags n)).setRip (site base 21)

theorem rowRead {base : Val} {s t u : Cpu} {n : Nat} (e : Entry base s)
    (h : Header base s t n) (r : Returned base s t u n) (valid : n < (input s).peers) :
    Retires base ([18,19,20].map (access base s n)) u (flagsLoaded base s u n) ∧
      (flagsLoaded base s u n).regs = (u.regs.set .rax ((input s).flagsAddress n)).set .rcx ((input s).flags n) ∧
      (flagsLoaded base s u n).mem = u.mem ∧ (flagsLoaded base s u n).ms = none := by
  let a := offsetLoaded base s u n
  let b := rowSelected base s u n
  let c := flagsLoaded base s u n
  have word : u.mem.readSize .q (slot s 3) = BitVec.ofNat 64 ((input s).flagsOffset n) := by
    rw [r.memory]
    exact readSize_writeSize_q _ _ _
  have offset : u.regs.rsp + 16#64 = slot s 3 := by
    rw [r.stack, show 16#64 = 8#64 + 8#64 by rfl, ← BitVec.add_assoc, slotNext s 1, slotNext s 2]
  have ip : u.rip + 5#64 = site base 19 := by
    rw [r.rip]
    change base + 60#64 + 5#64 = base + 65#64
    rw [BitVec.add_assoc]
    rfl
  have start := returnedImage e h r
  have e18 : Step base u a (access base s n 18) := by
    have step18 := wrapperStep 18 start r.running r.rip
    have obs : observation u instructions[18]! = access base s n 18 := by
      change (u.rip, [(false, Ea.addr {base := some .rsp, disp := 16} u _, 8)]) = _
      have disp : ((16 : Int) : Val) = 16#64 := rfl
      simp [Ea.addr, Ea.offset, Regs.get, r.rip, disp, offset, access, accessData]
    have instr : step instructions[18]! u = a := by
      change step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 16#64}), 5⟩ u = _
      simp [step, Cpu.stopped, Op.lockIllegal, r.running, wellFormed2, Operand.isMem,
        Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setRip, Ea.addr, Ea.offset, Regs.get, offset, word, ip,
        a, offsetLoaded, show (u.setReg .q .rax (BitVec.ofNat 64 ((input s).flagsOffset n))).ms = none from r.running]
    change Step base u (step instructions[18]! u) (observation u instructions[18]!) at step18
    rwa [obs, instr] at step18
  have aLive : a.ms = none := r.running
  have aMem : a.mem = u.mem := rfl
  have imgA : HasImage base a.mem := aMem ▸ start
  have e19 : Step base a b (access base s n 19) := wrapperStep 19 imgA aLive rfl
  have bIp : b.rip = site base 20 := by
    have jump : site base 19 + 3#64 = site base 20 := by
      change base + 65#64 + 3#64 = base + 68#64
      rw [BitVec.add_assoc]
      rfl
    change (step ⟨.bin .add .q (.reg .rax) (.reg .rbx), 3⟩ a).rip = _
    simp [step, Cpu.stopped, Op.lockIllegal, aLive, wellFormed2, Operand.isMem, Cpu.writeOperand,
      Cpu.setRip, Cpu.setFlags, Cpu.setReg, show a.rip = site base 19 from rfl, jump]
  have bRegs : b.regs = u.regs.set .rax ((input s).flagsAddress n) := by
    change (step ⟨.bin .add .q (.reg .rax) (.reg .rbx), 3⟩ a).regs = _
    simp [step, Cpu.stopped, Op.lockIllegal, aLive, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg,
      Cpu.writeOperand, Cpu.setRip, Cpu.setFlags, Cpu.setReg, Regs.get, Regs.set, Value.writeView,
      Value.trunc, Size.mask, Flags.add, Flags.addResult, r.running,
      show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes,
      a, offsetLoaded, r.state, Input.flagsAddress, address, BitVec.add_comm]
  have bMemLive : b.mem = u.mem ∧ b.ms = none := by
    change (step ⟨.bin .add .q (.reg .rax) (.reg .rbx), 3⟩ a).mem = u.mem ∧
      (step ⟨.bin .add .q (.reg .rax) (.reg .rbx), 3⟩ a).ms = none
    simp [step, Cpu.stopped, Op.lockIllegal, aLive, wellFormed2, Operand.isMem,
      Cpu.writeOperand, Cpu.setRip, Cpu.setFlags, Cpu.setReg, aMem]
  have flagWord : b.mem.readSize .q b.regs.rax = (input s).flags n := by
    rw [bMemLive.1,bRegs]
    exact returnedFlags e h r valid
  have e20 : Step base b c (access base s n 20) := by
    have edge := wrapperStep 20 (bMemLive.1 ▸ start) bMemLive.2 bIp
    have next : b.rip + 3#64 = site base 21 := by
      rw [bIp]
      change base + 68#64 + 3#64 = base + 71#64
      rw [BitVec.add_assoc]
      rfl
    have effect : step instructions[20]! b = c := by
      change step ⟨.mov .q (.reg .rcx) (.mem {base := some .rax}), 3⟩ b = _
      simp [step, Cpu.stopped, Op.lockIllegal, bMemLive.2, wellFormed2, Operand.isMem,
        Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setRip, Ea.addr, Ea.offset, Regs.get,
        flagWord, next, c, flagsLoaded, b]
    have obs : observation b instructions[20]! = access base s n 20 := by
      change (b.rip, [(false, Ea.addr {base := some .rax} b _, 8)]) = _
      simp [Ea.addr, Ea.offset, Regs.get, bIp, access, accessData,
        show b.regs.rax = (input s).flagsAddress n from congrArg Regs.rax bRegs]
    change Step base b (step instructions[20]! b) (observation b instructions[20]!) at edge
    rwa [effect, obs] at edge
  exact ⟨.next e18 (.next e19 (.next e20 (.done _))), congrArg (fun r => r.set .rcx ((input s).flags n)) bRegs,
    bMemLive.1, bMemLive.2⟩

end Libp2p.FanoutClearTopic.X86_64
