import Proofs.OnAppScoreX86_64Return

namespace Libp2p.OnAppScore.X86_64

open X86
open MplexHeader (Disjoint Span subspan)
open MplexHeader.X86_64.Memory (Agree)
open Peer.X86_64 (loadFinish testRax zeroFinish)

variable [placement : Placement] [peerPlacement : Peer.X86_64.Placement]

set_option maxRecDepth 14000
set_option maxHeartbeats 2200000
set_option linter.unusedSimpArgs false

theorem atSite {base s t event} (i : Fin 15) (loaded : HasImage base s.mem)
    (live : s.ms = none) (pc : s.rip = site base i)
    (effect : step instructions[i.val]! s = t)
    (trace : Peer.X86_64.observation s instructions[i.val]! = event) : Step base s t event :=
  trace ▸ effect ▸ Step.wrapper i live pc (fetch_site base s i loaded pc)

omit placement peerPlacement in
theorem add_node (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg .rax) (.mem {base := some .rsp, disp := 32}), 5⟩ s =
    let v := s.mem.readSize .q (s.regs.rsp + 32)
    ((s.setReg .q .rax (s.regs.rax + v)).setFlags
      (Flags.add .q s.regs.rax v s.flags)).setRip (s.rip + 5) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
    Ea.addr, Ea.offset, Regs.get, Value.writeView, Flags.add, Flags.addResult, Value.trunc, Size.mask]
  have mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp [mask]

omit placement peerPlacement in
theorem fetch_score (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .q (.reg .rdx) (.mem {base := some .rcx, disp := 8}), 4⟩ s =
      (s.setReg .q .rdx (s.mem.readSize .q (s.regs.rcx + 8))).setRip (s.rip + 4) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset,
    Regs.get, Value.writeView]

omit placement peerPlacement in
theorem store_score (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rax, disp := 120}) (.reg .rdx), 4⟩ s =
      (s.writeMem .q (s.regs.rax + 120) s.regs.rdx).setRip (s.rip + 4) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setRip, Ea.addr, Ea.offset, Regs.get, Cpu.writeMem,
    Value.trunc, Size.mask]
  have mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp [mask]

def afterTest (t : Cpu) : Cpu := testRax (loadFinish t .rax 48)

def hitStates (t : Cpu) : Cpu × Cpu × Cpu × Cpu × Cpu :=
  let a := t.setRip (t.rip + 2)
  let v := a.mem.readSize .q (a.regs.rsp + 32)
  let b := ((a.setReg .q .rax (a.regs.rax + v)).setFlags
      (Flags.add .q a.regs.rax v a.flags)).setRip (a.rip + 5)
  let c := loadFinish b .rcx 40
  let d := (c.setReg .q .rdx (c.mem.readSize .q (c.regs.rcx + 8))).setRip (c.rip + 4)
  let f := (d.writeMem .q (d.regs.rax + 120) d.regs.rdx).setRip (d.rip + 4)
  (a,b,c,d,f)

def selected (base : Val) (s t : Cpu) (g : Peer.Geometry) : Cpu :=
  if result s g = 0 then (afterTest t).setRip (site base 12)
  else (hitStates (afterTest t)).2.2.2.2

def finishState (base : Val) (s t : Cpu) (g : Peer.Geometry) : Cpu :=
  step ⟨.ret, 1⟩ (step ⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩
    (zeroFinish (selected base s t g) .rax))

theorem Retires.append {base s t u l r} (a : Retires base l s t) (b : Retires base r t u) :
    Retires base (l ++ r) s u := by
  induction a with
  | done => exact b
  | next edge _ ih => exact .next edge (ih b)

theorem peer_steps {base s t trace} (run : Peer.X86_64.Retires (leaf base) trace s t) :
    Retires base trace s t := by
  induction run with
  | done => exact .done _
  | next step _ ih => exact .next (.peer step) ih

theorem postcall_prefix {base s t extent g} (e : Entry base s extent g)
    (pc : t.rip = site base 5) (sp : t.regs.rsp = frame s)
    (live : t.ms = none) (mem : t.mem = peerMemory base s g) :
    Retires base [(site base 5, [(false, output s, 8)]), (site base 6, [])] t
      (afterTest t) ∧
    (afterTest t).rip = site base 7 ∧ (afterTest t).regs.rsp = frame s ∧
    (afterTest t).regs.rax = result s g ∧ (afterTest t).mem = peerMemory base s g ∧
    (afterTest t).ms = none := by
  let a := loadFinish t .rax 48
  have ha : a.rip = site base 6 := by
    change t.rip + 5#64 = _
    rw [pc, site, BitVec.add_assoc]
    rfl
  have hal : a.ms = none := live
  have loaded : HasImage base t.mem := mem.symm ▸ peer_loaded e
  have first : Step base t a (site base 5, [(false, output s, 8)]) := by
    refine atSite 5 loaded live pc (Peer.X86_64.load_finish t live .rax 48) ?_
    change Slot.X86_64.observation t (Instr.mk (.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 48})) 5) = _
    simp [Slot.X86_64.observation, YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
      Ea.addr, Ea.offset, Regs.get, Size.bytes, pc, sp, output]
  have second : Step base a (afterTest t) (site base 6, []) := by
    refine atSite 6 loaded hal ha (Peer.X86_64.test_rax a hal) ?_
    exact congrArg (fun p : Val => (p, [])) ha
  have dest : (afterTest t).rip = site base 7 := by
    change a.rip + 3#64 = _
    rw [ha, site, BitVec.add_assoc]
    rfl
  have value : (afterTest t).regs.rax = result s g := by
    change t.mem.readSize .q (t.regs.rsp + 48#64) = _
    rw [mem, sp]
    exact output_read e
  exact ⟨.next first (.next second (.done _)), dest, sp, value, mem, live⟩

end Libp2p.OnAppScore.X86_64
