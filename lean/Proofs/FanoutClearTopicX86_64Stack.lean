import Proofs.FanoutClearTopicX86_64Memory
import Proofs.QCloseX86_64Steps

namespace Libp2p.FanoutClearTopic.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree)

set_option linter.unusedSimpArgs false

theorem slotFrame (s : Cpu) {i : Nat} (fit : i < 9) :
    ∀ {a}, Span (slot s i) 8 a → Span (frame s) 72 a :=
  fun h => subspan (by omega : 8*i + 8 ≤ 72) h

theorem nextSlot (s : Cpu) (i : Nat) : slot s (i+1) - 8#64 = slot s i := by
  simp only [slot, address, Nat.mul_add, Nat.mul_one, BitVec.ofNat_add, ← BitVec.add_assoc]
  exact BitVec.add_sub_cancel _ _

theorem initialSlot (s : Cpu) : slot s 8 = s.regs.rsp := by
  exact BitVec.sub_add_cancel _ _

theorem pushEffect (s : Cpu) (live : s.ms = none) (r : GPR) (width : Nat) :
    let t := step ⟨.push .q (.reg r), width⟩ s
    t = {s with
      regs := s.regs.set .rsp (s.regs.rsp - 8)
      mem := s.mem.writeSize .q (s.regs.rsp - 8) (s.regs.get r)
      rip := s.rip + BitVec.ofNat 64 width} := by
  simp [step, Cpu.stopped, Op.lockIllegal, live, Cpu.readOperand, Cpu.getReg,
    Cpu.push, Cpu.writeMem, Cpu.setReg, Cpu.setRip, Regs.get, Value.writeView]

def pushState (s : Cpu) (r : GPR) (width : Nat) : Cpu :=
  {s with regs := s.regs.set .rsp (s.regs.rsp - 8)
          mem := s.mem.writeSize .q (s.regs.rsp - 8) (s.regs.get r)
          rip := s.rip + BitVec.ofNat 64 width}

theorem stackImage {base : Val} {m n : Mem} (agree : Agree m n base 123)
    (loaded : HasImage base n) : HasImage base m := by
  unfold HasImage memoryImage at *
  refine Eq.trans ?_ loaded
  apply List.map_congr_left
  intro i inside
  rw [agree _ ⟨i, List.mem_range.mp inside, rfl⟩]

theorem pushStep {base : Val} {s t : Cpu} (i : Fin 37) (r : GPR) (width j : Nat)
    (decoded : instructions[i.val]! = ⟨.push .q (.reg r), width⟩)
    (image : HasImage base t.mem) (live : t.ms = none) (pc : t.rip = site base i.val)
    (stack : t.regs.rsp = slot s (j+1))
    (event : access base s 0 i.val = (site base i.val, [(true, slot s j, 8)])) :
    Step base t (pushState t r width) (access base s 0 i.val) := by
  have run := wrapperStep i image live pc
  rw [decoded, pushEffect t live r width] at run
  have observed : observation t ⟨.push .q (.reg r), width⟩ = access base s 0 i.val := by
    rw [event]
    simp [observation, pc, stack, nextSlot]
  change Step base t (pushState t r width) _ at run
  rwa [observed] at run

def saveRBX (s : Cpu) : Cpu := pushState s .rbx 1
def saveRBP (s : Cpu) : Cpu := pushState (saveRBX s) .rbp 1
def saveR12 (s : Cpu) : Cpu := pushState (saveRBP s) .r12 2
def saveR13 (s : Cpu) : Cpu := pushState (saveR12 s) .r13 2

theorem pushStack (s t : Cpu) (r : GPR) (w k : Nat) (sp : t.regs.rsp = slot s (k+1)) :
    (pushState t r w).regs.rsp = slot s k := by
  change t.regs.rsp - 8 = slot s k
  rw [sp]
  exact nextSlot s k

theorem pushedImage {base : Val} {s t : Cpu} {k w : Nat} {r : GPR} (e : Entry base s)
    (image : HasImage base t.mem) (sp : t.regs.rsp = slot s (k+1)) (fit : k < 9) :
    HasImage base (pushState t r w).mem := by
  change HasImage base (t.mem.writeSize .q (t.regs.rsp - 8#64) _)
  rw [sp, nextSlot]
  apply stackImage _ image
  refine (show Agree t.mem t.mem base 123 from fun _ _ => rfl).writeWord ?_
  intro a code stack
  exact e.frameCode a (slotFrame s fit stack) code

theorem saveRegisters {base : Val} {s : Cpu} (e : Entry base s) :
    Retires base ([0,1,2,3].map (access base s 0)) s (saveR13 s) ∧
    (saveR13 s).regs.rsp = slot s 4 ∧ (saveR13 s).rip = site base 4 ∧
    HasImage base (saveR13 s).mem := by
  have sp0 : s.regs.rsp = slot s 8 := (initialSlot s).symm
  have sp1 : (saveRBX s).regs.rsp = slot s 7 := pushStack s s .rbx 1 7 sp0
  have sp2 : (saveRBP s).regs.rsp = slot s 6 := pushStack s (saveRBX s) .rbp 1 6 sp1
  have sp3 : (saveR12 s).regs.rsp = slot s 5 := pushStack s (saveRBP s) .r12 2 5 sp2
  have sp4 : (saveR13 s).regs.rsp = slot s 4 := pushStack s (saveR12 s) .r13 2 4 sp3
  have image1 : HasImage base (saveRBX s).mem := pushedImage e e.image sp0 (by decide)
  have image2 : HasImage base (saveRBP s).mem := pushedImage e image1 sp1 (by decide)
  have image3 : HasImage base (saveR12 s).mem := pushedImage e image2 sp2 (by decide)
  have image4 : HasImage base (saveR13 s).mem := pushedImage e image3 sp3 (by decide)
  have pc1 : (saveRBX s).rip = site base 1 := by
    change s.rip + 1#64 = base + 1#64
    rw [e.pc]
  have pc2 : (saveRBP s).rip = site base 2 := by
    change s.rip + 1#64 + 1#64 = base + 2#64
    rw [e.pc, BitVec.add_assoc]
    rfl
  have pc3 : (saveR12 s).rip = site base 3 := by
    change s.rip + 1#64 + 1#64 + 2#64 = base + 4#64
    rw [e.pc]
    simp only [BitVec.add_assoc]
    rfl
  have pc4 : (saveR13 s).rip = site base 4 := by
    change s.rip + 1#64 + 1#64 + 2#64 + 2#64 = base + 6#64
    rw [e.pc]
    simp only [BitVec.add_assoc]
    rfl
  have p0 : Step base s (saveRBX s) (access base s 0 0) :=
    pushStep 0 .rbx 1 7 rfl e.image e.running (by change s.rip = base + 0#64; rw [BitVec.add_zero]; exact e.pc) sp0 rfl
  have p1 : Step base (saveRBX s) (saveRBP s) (access base s 0 1) :=
    pushStep 1 .rbp 1 6 rfl image1 e.running pc1 sp1 rfl
  have p2 : Step base (saveRBP s) (saveR12 s) (access base s 0 2) :=
    pushStep 2 .r12 2 5 rfl image2 e.running pc2 sp2 rfl
  have p3 : Step base (saveR12 s) (saveR13 s) (access base s 0 3) :=
    pushStep 3 .r13 2 4 rfl image3 e.running pc3 sp3 rfl
  exact ⟨.next p0 (.next p1 (.next p2 (.next p3 (.done _)))), sp4, pc4, image4⟩

end Libp2p.FanoutClearTopic.X86_64
