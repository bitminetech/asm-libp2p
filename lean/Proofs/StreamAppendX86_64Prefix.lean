import Proofs.StreamAppendX86_64Steps

namespace Libp2p.StreamAppend.X86_64

open X86
open ShellSize.X86_64 (mov_load compare_immediate compare trunc_quad)

set_option maxRecDepth 6500
set_option maxHeartbeats 4500000
set_option linter.unusedSimpArgs false

def oldCount (i : Input) : Val := BitVec.ofNat 64 (pending i.queue)
def incomingLength (i : Input) : Val := BitVec.ofNat 64 i.incoming.length

theorem indexed_load (s : Cpu) (live : s.ms = none) :
    step instructions[5]! s =
      advanceReg s .rax (s.mem.readSize .q (s.regs.rdi + s.regs.rsi + 8#64)) 5 := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, index := some .rsi, disp := 8}),5⟩ s = _
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Scale.toVal, advanceReg, address]
  rfl

theorem cmpZero (a : Val) (flags : Flags) :
    (Flags.sub .q a noneOffset flags).zf = (a == noneOffset) := by
  simp only [Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult, trunc_quad]
  apply Bool.eq_iff_iff.mpr
  simp [BitVec.sub_eq_iff_eq_add]

structure PrefixResult (i : Input) (s t : Cpu) : Prop where
  memory : t.mem = s.mem
  state : t.regs.rdi = i.state
  offset : t.regs.rsi = i.incoming.offset
  slot : t.regs.rdx = i.slot
  tail : t.regs.rcx = last i.queue
  count : t.regs.r8 = oldCount i
  length : t.regs.rax = incomingLength i
  selected : t.flags.zf = (last i.queue == noneOffset)
  stack : t.regs.rsp = s.regs.rsp
  live : t.ms = none
  kept : ∀ r : GPR, r ∉ [.rsi,.rdx,.rcx,.r8,.rax] → t.regs.get r = s.regs.get r
  oracle : t.oracle = s.oracle
  ambientEq : VarintLength.X86_64.ambient t = VarintLength.X86_64.ambient s

def prelude : List Nat := [0,1,2,3,4,5,6]

theorem runPrefix {base : Val} {i : Input} {s : Cpu} (e : Entry base i s) :
    Ready base i s.regs.rsp s prelude ∧
    (replay s prelude).rip = site base 7 ∧ PrefixResult i s (replay s prelude) := by
  let a := advanceReg s .rdx i.stream 3
  let b := advanceReg a .rsi i.incoming.offset 4
  let c := sumStep b .rdx .rdi 3
  let d := advanceReg c .rcx (last i.queue) 4
  let f := advanceReg d .r8 (oldCount i) 4
  let g := advanceReg f .rax (incomingLength i) 5
  let t := compare g .rcx noneOffset 4
  have argState := e.arguments.1
  have argInput := e.arguments.2
  have q0 : s.mem.readSize .q i.query = i.stream := e.words ▸ e.wellFormed.query.1
  have q1 : s.mem.readSize .q (address i.query 8) = i.incoming.offset := e.words ▸ e.wellFormed.query.2
  have tail : s.mem.readSize .q (address i.slot tailOffset) = last i.queue := e.words ▸ e.wellFormed.tail
  have bytes : s.mem.readSize .q (address i.slot bytesOffset) = oldCount i := e.words ▸ e.wellFormed.bytes
  have len : s.mem.readSize .q (address (i.state + i.incoming.offset) lengthOffset) = incomingLength i :=
    e.words ▸ (e.wellFormed.lengths _ (by simp)).1
  have live := e.running
  have go0 : step instructions[0]! s = a := by
    change step ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi}),3⟩ s = _
    rw [mov_load s .rdx .rsi 0 3 live]
    simp only [show (0 : Val) = 0#64 from rfl, BitVec.add_zero]
    change advanceReg s .rdx (s.mem.readSize .q s.regs.rsi) 3 = _
    rw [argInput,q0]
  have go1 : step instructions[1]! a = b := by
    change step ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi, disp := 8}),4⟩ a = _
    rw [mov_load a .rsi .rsi 8 4 live]
    change advanceReg a .rsi (s.mem.readSize .q (address s.regs.rsi 8)) 4 = _
    rw [argInput,q1]
  have go2 : step instructions[2]! b = c := sumStep_eq b .rdx .rdi 3 live
  have cSlot : c.regs.rdx = i.slot := by
    change i.stream + s.regs.rdi = _
    rw [argState, BitVec.add_comm]
    rfl
  have go3 : step instructions[3]! c = d := by
    change step ⟨.mov .q (.reg .rcx) (.mem {base := some .rdx, disp := 96}),4⟩ c = _
    rw [mov_load c .rcx .rdx 96 4 live]
    change advanceReg c .rcx (s.mem.readSize .q (address c.regs.rdx tailOffset)) 4 = _
    rw [cSlot,tail]
  have go4 : step instructions[4]! d = f := by
    change step ⟨.mov .q (.reg .r8) (.mem {base := some .rdx, disp := 104}),4⟩ d = _
    rw [mov_load d .r8 .rdx 104 4 live]
    change advanceReg d .r8 (s.mem.readSize .q (address c.regs.rdx bytesOffset)) 4 = _
    rw [cSlot,bytes]
  have fState : f.regs.rdi = i.state := argState
  have fOff : f.regs.rsi = i.incoming.offset := rfl
  have go5 : step instructions[5]! f = g := by
    rw [indexed_load f live, fState, fOff]
    change advanceReg f .rax (s.mem.readSize .q (address (i.state + i.incoming.offset) lengthOffset)) 5 = _
    rw [len]
  have go6 : step instructions[6]! g = t := compare_immediate g .rcx noneOffset 4 live
  have pc (n : Nat) : address s.rip n = address base n := congrArg (fun a => address a n) e.pc
  have ripA : a.rip = site base 1 := pc 3
  have ripB : b.rip = site base 2 := by
    change s.rip + 3#64 + 4#64 = address base 7
    simpa [BitVec.add_assoc] using pc 7
  have ripC : c.rip = site base 3 := by
    change s.rip + 3#64 + 4#64 + 3#64 = address base 10
    simpa [BitVec.add_assoc] using pc 10
  have ripD : d.rip = site base 4 := by
    change s.rip + 3#64 + 4#64 + 3#64 + 4#64 = address base 14
    simpa [BitVec.add_assoc] using pc 14
  have ripF : f.rip = site base 5 := by
    change s.rip + 3#64 + 4#64 + 3#64 + 4#64 + 4#64 = address base 18
    simpa [BitVec.add_assoc] using pc 18
  have ripG : g.rip = site base 6 := by
    change s.rip + 3#64 + 4#64 + 3#64 + 4#64 + 4#64 + 5#64 = address base 23
    simpa [BitVec.add_assoc] using pc 23
  have ripT : t.rip = site base 7 := by
    change s.rip + 3#64 + 4#64 + 3#64 + 4#64 + 4#64 + 5#64 + 4#64 = address base 27
    simpa [BitVec.add_assoc] using pc 27
  have getInput : s.regs.get .rsi = i.query := argInput
  have getA : a.regs.get .rsi = i.query := argInput
  have getC : c.regs.get .rdx = i.slot := cSlot
  have getD : d.regs.get .rdx = i.slot := cSlot
  have getState : f.regs.get .rdi = i.state := fState
  have getOffset : f.regs.get .rsi = i.incoming.offset := fOff
  have zeroSite : site base 0 = base := by change base + 0#64 = base; simp
  constructor
  · unfold prelude
    refine .next (by decide) e.loaded live (by change s.rip = base + 0#64; simpa using e.pc) ?_ ?_
    · simp [observation, instructions, sites, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Scale.toVal, Size.bytes,
        eventAt, data, address, tailOffset, bytesOffset, lengthOffset, e.pc,getInput,zeroSite]
    rw [go0]
    refine .next (by decide) e.loaded live ripA ?_ ?_
    · simp [observation, instructions, sites, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Scale.toVal, Size.bytes,
        eventAt, data, address, tailOffset, bytesOffset, lengthOffset, ripA,getA]
    rw [go1]
    refine .next (by decide) e.loaded live ripB ?_ ?_
    · exact congrArg (fun r => (r, ([] : List Access))) ripB
    rw [go2]
    refine .next (by decide) e.loaded live ripC ?_ ?_
    · simp [observation, instructions, sites, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Scale.toVal, Size.bytes,
        eventAt, data, address, tailOffset, bytesOffset, lengthOffset, ripC,getC]
    rw [go3]
    refine .next (by decide) e.loaded live ripD ?_ ?_
    · simp [observation, instructions, sites, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Scale.toVal, Size.bytes,
        eventAt, data, address, tailOffset, bytesOffset, lengthOffset, ripD,getD]
    rw [go4]
    refine .next (by decide) e.loaded live ripF ?_ ?_
    · simp [observation, instructions, sites, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Scale.toVal, Size.bytes,
        eventAt, data, address, tailOffset, bytesOffset, lengthOffset, ripF,getState,getOffset]
    rw [go5]
    exact .next (by decide) e.loaded live ripG (congrArg (fun r => (r, ([] : List Access))) ripG) (.done _)
  · simp only [prelude,replay]
    rw [go0,go1,go2,go3,go4,go5,go6]
    refine ⟨ripT,rfl,argState,rfl,cSlot,rfl,rfl,rfl,cmpZero _ _,rfl,live,?_,rfl,rfl⟩
    intro r keep
    cases r <;> first | rfl | simp_all

end Libp2p.StreamAppend.X86_64
