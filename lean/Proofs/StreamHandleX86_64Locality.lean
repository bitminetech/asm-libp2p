import Proofs.StreamHandleX86_64Execution
import Proofs.MplexHeaderX86_64Concurrency

namespace Libp2p.StreamHandle.X86_64

open X86
open MplexHeader (Span)
open VarintLength.X86_64 (RelatedPatch ReadEq StateEq may_readN writeN_commute)

variable [placement : Placement]

set_option linter.unusedSimpArgs false

-- Refer to the checked generic machine-step lemmas in the previously pinned modules.
macro "mplexLocal " decl:ident : term => do
  let pre := Lean.Name.num `_private.Proofs.MplexHeaderX86_64Concurrency 0
  pure (Lean.mkIdent (pre ++ `Libp2p.MplexHeader.X86_64 ++ decl.getId))

macro "handleLocalStep" : term => do
  let pre := Lean.Name.num `_private.Proofs.HandleX86_64Concurrency 0
  pure (Lean.mkIdent (pre ++ `Libp2p.Handle.X86_64.step_replay))

omit placement in
private theorem peer_load {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (running : s.ms = none) (r : GPR) (d : Val) (n : Nat)
    (away : ∀ j < 8, s.regs.get r + d + BitVec.ofNat 64 j ≠ a) :
    let i : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some r, disp := d}), n⟩
    RelatedPatch (step i s) (step i t) a b := by
  let m := t.mem
  have same : m.readSize .q (s.regs.get r + d) = s.mem.readSize .q (s.regs.get r + d) := by
    apply may_readN
    intro j hj
    rw [related.2, Mem.read_write_ne _ _ _ _ (away j hj)]
  simp only
  rw [related.1]
  have preserved :
      step ⟨.mov .q (.reg .rax) (.mem {base := some r, disp := d}), n⟩ {s with mem := m} =
        {step ⟨.mov .q (.reg .rax) (.mem {base := some r, disp := d}), n⟩ s with mem := m} := by
    simp only [Regs.get] at same
    simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
      Ea.addr, Ea.offset, Regs.get, Value.writeView, same]
  rw [preserved]
  refine ⟨rfl, ?_⟩
  change ReadEq m ((step ⟨.mov .q (.reg .rax) (.mem {base := some r, disp := d}), n⟩ s).mem.write a b)
  rw [(load_word s running r d n).2.1]
  exact related.2

omit placement in
private theorem peer_compute {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (running : s.ms = none) (desc : Bool) :
    let i := if desc then
      (⟨.lea .q .rsi {base := some .rsp, disp := 32#64}, 5⟩ : Instr)
      else ⟨.mov .q (.reg .rax) (.imm 0x1d37a6f4e#64), 10⟩
    RelatedPatch (step i s) (step i t) a b := by
  cases desc
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [related.1]
    refine ⟨by simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip],
      ?_⟩
    rw [(scale_word s running).2.1, (scale_word {s with mem := t.mem} running).2.1]
    exact related.2
  · simp only [↓reduceIte]
    rw [related.1]
    refine ⟨by simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.setReg, Cpu.setRip, Ea.offset, Regs.get],
      ?_⟩
    rw [(set_descriptor s running).2.1, (set_descriptor {s with mem := t.mem} running).2.1]
    exact related.2

set_option maxHeartbeats 4000000 in
private theorem instruction_patch {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (running : s.ms = none) (site : Fin 11)
    (apart : PeerSafe (observation s instructions[site.val]!) a) :
    RelatedPatch (step instructions[site.val]! s) (step instructions[site.val]! t) a b := by
  obtain ⟨i, bound⟩ := site
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (mplexLocal peer_neutral) related running .rsp false 56
  · apply peer_load related running .rsi 0 3
    apply apart false _ 8
    simp [observation, Handle.X86_64.observation, instructions, sites, setup,
      YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
      Ea.addr, Ea.offset, Regs.get, Scale.toVal]
  · apply (mplexLocal peer_spill) related running .rax 32 5
    intro j jn
    exact (apart true (s.regs.rsp + 32#64) 8 (by
      simp [observation, Handle.X86_64.observation, instructions, sites, setup,
        YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
        Ea.addr, Ea.offset, Regs.get]) j jn).symm
  · apply peer_load related running .rdi 1312 7
    apply apart false _ 8
    simp [observation, Handle.X86_64.observation, instructions, sites, setup,
      YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
      Ea.addr, Ea.offset, Regs.get]
  · apply (mplexLocal peer_spill) related running .rax 40 5
    intro j jn
    exact (apart true (s.regs.rsp + 40#64) 8 (by
      simp [observation, Handle.X86_64.observation, instructions, sites, setup,
        YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
        Ea.addr, Ea.offset, Regs.get]) j jn).symm
  · exact peer_compute related running false
  · apply (mplexLocal peer_spill) related running .rax 48 5
    intro j jn
    exact (apart true (s.regs.rsp + 48#64) 8 (by
      simp [observation, Handle.X86_64.observation, instructions, sites, setup,
        YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
        Ea.addr, Ea.offset, Regs.get]) j jn).symm
  · exact peer_compute related running true
  · apply (mplexLocal peer_call) related running callDelta
    intro j jn
    exact (apart true (s.regs.rsp - 8#64) 8 List.mem_cons_self j jn).symm
  · exact (mplexLocal peer_neutral) related running .rsp true 56
  · exact (mplexLocal peer_return) related running (apart false s.regs.rsp 8 List.mem_cons_self)

private theorem fetch_peer {base : Val} {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (outside : ¬ Span base image.length a) :
    fetch base t = fetch base s := by
  have pc := congrArg Cpu.rip related.1
  have bytes : memoryImage base t.mem = memoryImage base s.mem := by
    unfold memoryImage
    apply List.map_congr_left
    intro i member
    rw [related.2, Mem.read_write_ne _ _ _ _ (fun hit => outside ⟨i, List.mem_range.mp member, hit.symm⟩)]
  unfold fetch
  rw [pc, bytes]

omit placement in
private theorem observation_mem (s : Cpu) (m : Mem) (inst : Instr) :
    observation {s with mem := m} inst = observation s inst := by
  cases inst with
  | mk op width => cases op <;> rfl

theorem Step.patch {base : Val} {s after patched : Cpu} {event : Handle.X86_64.Event}
    {a : Val} {b : BitVec 8} (current : Step base s after event)
    (related : RelatedPatch s patched a b) (code : CodeSafe base a) (data : PeerSafe event a) :
    ∃ next, Step base patched next event ∧ RelatedPatch after next a b := by
  cases current with
  | caller inner =>
    cases inner with
    | exec site running pc fetched =>
      have running' : patched.ms = none := (congrArg Cpu.ms related.1).trans running
      have pc' := (congrArg Cpu.rip related.1).trans pc
      have fetched' := (fetch_peer related code.1).trans fetched
      have observed : observation patched instructions[site.val]! =
          observation s instructions[site.val]! := by rw [related.1, observation_mem]
      refine ⟨step instructions[site.val]! patched, ?_, instruction_patch related running site data⟩
      rw [← observed]
      exact .caller (.exec site running' pc' fetched')
  | callee mapped step =>
    obtain ⟨next, ran, h⟩ := handleLocalStep step related
      (fun i lt hit => code.2 ⟨i, lt, hit.symm⟩) data
    exact ⟨next, .callee mapped ran, h⟩

end Libp2p.StreamHandle.X86_64
