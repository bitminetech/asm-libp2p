import Requirements.StreamAppendX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.VarintLengthX86_64Concurrency
import Proofs.StreamAppendReference

namespace Libp2p.StreamAppend.X86_64

open X86
open ShellSize.X86_64 (mov_load mov_store mov_reg return_step zero_reg32)

def replay (s : Cpu) : List Nat → Cpu
  | [] => s
  | i :: rest => replay (step (instructions)[i]! s) rest

inductive Ready (base : Val) (input : Input) (stack : Val) : Cpu → List Nat → Prop
  | done (s : Cpu) : Ready base input stack s []
  | next {s : Cpu} {n : Nat} {rest : List Nat}
      (bound : n < offsets.length) (loaded : ImageLoaded base s.mem)
      (running : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 offsets[n])
      (event : observation s instructions[n]! = eventAt base input stack n)
      (ready : Ready base input stack (step instructions[n]! s) rest) :
      Ready base input stack s (n :: rest)

theorem Ready.retires {base stack : Val} {input : Input} {s : Cpu} {indices : List Nat}
    (ready : Ready base input stack s indices) : Runs base indices.length s (replay s indices) := by
  induction ready with
  | done => exact .refl _
  | @next s i rest bound loaded running pc _ _ ih =>
    exact .step running (fetch_site base s i bound loaded pc) ih

theorem Ready.observed {base stack : Val} {input : Input} {s : Cpu} {indices : List Nat}
    (ready : Ready base input stack s indices) :
    Retires base (indices.map (eventAt base input stack)) s (replay s indices) := by
  induction ready with
  | done => exact .done _
  | @next s i rest bound loaded running pc event _ ih =>
    simp only [List.map_cons, replay]
    rw [← event]
    have bound' : i < (instructions).length := bound
    have fetched := fetch_site base s i bound loaded pc
    simp only [getElem!_pos (instructions) i bound'] at fetched ih ⊢
    exact .next (.exec ⟨i, bound'⟩ running fetched) ih

set_option linter.unnecessarySimpa false in
@[simp] private theorem get_quad (s : Cpu) (dst src : GPR) (v : Val) :
    (s.setReg .q dst v).regs.get src = if src = dst then v else s.regs.get src := by
  by_cases h : src = dst
  · subst src
    simpa [Cpu.getReg] using
      Cpu.getReg_setReg_same s .q dst v
  · simpa [Cpu.getReg, h] using
      Cpu.getReg_setReg_ne s .q .q dst src v (Ne.symm h)

@[simp] private theorem setRip_ms (s : Cpu) (target : Val) : (s.setRip target).ms = s.ms := rfl
@[simp] private theorem setFlags_ms (s : Cpu) (f : Flags) : (s.setFlags f).ms = s.ms := rfl

theorem runs_deterministic {base : Val} {n : Nat} {s left right : Cpu}
    (a : Runs base n s left) (b : Runs base n s right) : left = right := by
  induction a generalizing right with
  | refl => cases b; rfl
  | step running fetched next ih =>
    cases b with
    | step _ other suffix =>
      rw [fetched] at other
      cases other
      exact ih suffix


def advanceReg (s : Cpu) (dst : GPR) (v : Val) (n : Nat) : Cpu :=
  (s.setReg .q dst v).setRip (address s.rip n)

def sumStep (s : Cpu) (dst src : GPR) (n : Nat) : Cpu :=
  let a := s.regs.get dst
  let b := s.regs.get src
  advanceReg (s.setFlags (Flags.add .q a b s.flags)) dst (a + b) n

theorem sumStep_eq (s : Cpu) (dst src : GPR) (n : Nat) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg dst) (.reg src), n⟩ s = sumStep s dst src n := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Flags.addResult, sumStep, advanceReg, address]

end Libp2p.StreamAppend.X86_64
