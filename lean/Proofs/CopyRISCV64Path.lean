import Proofs.CopyRISCV64Transfer

namespace Libp2p.Copy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline (Address)
open Discv5.RISCV64.LinuxRAM

inductive Run (base : Address) : List Index → Machine → Machine → Prop where
  | done (s : Machine) : Run base [] s s
  | step {i : Index} {trail : List Index} {s t u : Machine} :
      Fetched base i s t → Run base trail t u → Run base (i :: trail) s u

theorem Run.single {base : Address} {i : Index} {s t : Machine}
    (step : Fetched base i s t) : Run base [i] s t :=
  .step step (.done t)

theorem Run.append {base : Address} {xs ys : List Index} {s t u : Machine}
    (left : Run base xs s t) (right : Run base ys t u) : Run base (xs ++ ys) s u := by
  induction left with
  | done => exact right
  | step one _ ih => exact .step one (ih right)

inductive FirstReturn (base target : Address) : List Index → Machine → Machine → Prop where
  | stop {s : Machine} (returned : s.regs.get? .PC = some target) : FirstReturn base target [] s s
  | step {i : Index} {tail : List Index} {s t u : Machine}
      (outside : sitePC base i ≠ target) (fetch : Fetched base i s t)
      (rest : FirstReturn base target tail t u) : FirstReturn base target (i :: tail) s u

theorem Run.firstReturn {base target : Address} {trail : List Index} {s t : Machine}
    (run : Run base trail s t) (returned : t.regs.get? .PC = some target)
    (outside : ∀ i : Index, sitePC base i ≠ target) : FirstReturn base target trail s t := by
  induction run with
  | done => exact .stop returned
  | step fetch _ ih => exact .step (outside _) fetch (ih returned)

theorem FirstReturn.returned {base target : Address} {trail : List Index} {s t : Machine}
    (run : FirstReturn base target trail s t) : t.regs.get? .PC = some target := by
  induction run with
  | stop pc => exact pc
  | step _ _ _ ih => exact ih

inductive Exit : Index → Index → Word → Prop where
  | success : Exit 41 42 0
  | tooSmall : Exit 43 44 1
  | invalid : Exit 45 46 2

theorem Exit.codeInstruction {i j : Index} {status : Word} (exit : Exit i j status) :
    Immediate i (.Regidx 0) (.Regidx GPR.descriptor.index) (· + status) := by
  cases exit
  · exact .success
  · exact .tooSmall
  · exact .invalid

theorem Exit.returnInstruction {i j : Index} {status : Word} (exit : Exit i j status) :
    Return j := by
  cases exit
  · exact .success
  · exact .tooSmall
  · exact .invalid

theorem Exit.next {base : Address} {i j : Index} {status : Word} (exit : Exit i j status) :
    sequentialTarget base i = sitePC base j := by cases exit <;> simp only [sequentialTarget, sitePC, BitVec.add_assoc] <;> rfl

def setStatus (base : Address) (i : Index) (status : Word) (s : Machine) : Machine :=
  put (GPR.descriptor.set (staged base i s) status) .PC (sequentialTarget base i)

theorem setStatus_link (base : Address) (i : Index) (status : Word) (s : Machine) :
    (setStatus base i status s).regs.get? .x1 = s.regs.get? .x1 := by
  unfold setStatus GPR.set staged
  rw [read_put_other _ .PC .x1 _ (by decide)]
  rw [read_put_other _ GPR.descriptor.reg .x1 _ (by decide)]
  exact read_put_other _ .nextPC .x1 _ (by decide)

theorem finish {mapping : LinuxMapping} {base target : Address} {s : Machine} {i j : Index}
    {status : Word} (exit : Exit i j status) (code : CodeAt mapping base i s)
    (returnCode : CodeAt mapping base j (setStatus base i status s))
    (link : s.regs.get? .x1 = some target) (even : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run (staged base j (setStatus base i status s)) =
      .ok true (staged base j (setStatus base i status s)))
    (landing : (currentlyEnabled .Ext_Zicfilp).run (staged base j (setStatus base i status s)) =
      .ok false (staged base j (setStatus base i status s))) :
    ∃ t, Run base [i, j] s t ∧ t.regs.get? .PC = some target ∧
      GPR.descriptor.get t = some status ∧ t.mem = s.mem := by
  let middle := setStatus base i status s
  have statusStep : Fetched base i s middle := by
    have zero : (0 : Word) + status = status := by
      cases exit <;> decide
    have one := literalFetched code exit.codeInstruction
    change Fetched base i s (setStatus base i (0 + status) s) at one
    rw [zero] at one
    exact one
  have returnStep := returnFetched returnCode exit.returnInstruction
    ((setStatus_link base i status s).trans link) even compressed landing
  refine ⟨_, .step statusStep (.single returnStep), read_put _ _ _, ?_, rfl⟩
  simp only [GPR.getPC, staged, GPR.getNext]
  change GPR.descriptor.get middle = some status
  unfold middle setStatus
  rw [GPR.getPC, GPR.getSet]

end Libp2p.Copy.RISCV64
