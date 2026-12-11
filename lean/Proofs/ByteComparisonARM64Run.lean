import Models.ByteComparisonARM64
import Proofs.ByteEqualityARM64Equal

namespace Libp2p.ByteComparison.ARM64

open Arm64
open ByteEquality.ARM64 (Address Event)

def accessAt (state : State) (site : Site) : List ByteEquality.ARM64.DataAccess :=
  match site.val with
  | 0 => [⟨state.sp - 16#64, 8, true⟩, ⟨state.sp - 8#64, 8, true⟩]
  | 2 => [⟨state.readReg64 .x0 + 32#64, 8, false⟩, ⟨state.readReg64 .x0 + 40#64, 8, false⟩]
  | 5 => [⟨state.readReg64 .x0, 8, false⟩, ⟨state.readReg64 .x0 + 8#64, 8, false⟩]
  | 10 => [⟨state.readReg64 .x0 + 16#64, 8, false⟩, ⟨state.readReg64 .x0 + 24#64, 8, false⟩]
  | 15 => [⟨state.readReg64 .x3, 8, true⟩]
  | 21 => [⟨state.sp, 8, false⟩, ⟨state.sp + 8#64, 8, false⟩]
  | _ => []

def step (base : Address) (site : Site) (s t : State) : Prop :=
  s.pc = pcAt base site ∧ s.status = .Running ∧
    (program base).fetchMem s.mem s.pc = some (instructions[site.val]'site.isLt) ∧
    t = (program base).evalInst (instructions[site.val]'site.isLt) s

theorem fetch_step {base : Address} {s : State} (loaded : ImageLoaded base s.mem)
    (site : Site) (pc : s.pc = pcAt base site) (live : s.status = .Running) :
    step base site s ((program base).evalInst (instructions[site.val]'site.isLt) s) :=
  ⟨pc, live, pc ▸ fetch_instruction loaded site, rfl⟩

inductive Run (base : Address) : List Event → State → State → Prop where
  | done (s : State) : Run base [] s s
  | wrapper {i events s t final} : step base i s t → Run base events t final →
      Run base ((s.pc, accessAt s i) :: events) s final
  | callee {sites leftEvents rightEvents s t final} :
      ByteEquality.ARM64.Run (callee base) sites leftEvents s t →
      Run base rightEvents t final →
      Run base (leftEvents ++ rightEvents) s final

theorem Run.trans {base : Address} {s t u : State} {first second : List Event}
    (a : Run base first s t) (b : Run base second t u) :
    Run base (first ++ second) s u := by
  induction a with
  | done => exact b
  | wrapper p _ ih => exact .wrapper p (ih b)
  | callee p _ ih =>
    rw [List.append_assoc]
    exact .callee p (ih b)

theorem callee_steps_until {base stop : Address} {sites events s t u}
    (run : ByteEquality.ARM64.Run (callee base) sites events s t)
    (outside : ∀ i : ByteEquality.ARM64.Site, stop ≠ ByteEquality.ARM64.pcAt (ARM64.callee base) i)
    (rest : StepsUntil (program base) (fun v => v.pc = stop) t u) :
    StepsUntil (program base) (fun v => v.pc = stop) s u := by
  induction run with
  | done => exact rest
  | @step i _ _ _ _ _ first _ ih =>
    cases first with
    | exec pc live fetched =>
      exact .step (by simpa [pc] using Ne.symm (outside i)) (.exec live fetched) (ih rest)

theorem Run.steps_until {base stop : Address} {events s t} (run : Run base events s t)
    (outside : ∀ i : Site, stop ≠ pcAt base i)
    (outsideCallee : ∀ i : ByteEquality.ARM64.Site, stop ≠ ByteEquality.ARM64.pcAt (ARM64.callee base) i) :
    StepsUntil (program base) (fun v => v.pc = stop) s t := by
  induction run with
  | done => exact .refl _
  | @wrapper i _ _ _ _ h _ ih =>
    obtain ⟨pc, live, fetched, rfl⟩ := h
    exact .step (by simpa [pc] using Ne.symm (outside i)) (.exec live fetched) ih
  | callee inner _ ih => exact callee_steps_until inner outsideCallee ih

end Libp2p.ByteComparison.ARM64
