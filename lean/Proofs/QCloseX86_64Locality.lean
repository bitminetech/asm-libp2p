import Requirements.QCloseX86_64Equal
import Proofs.QCloseX86_64ReturnSteps
import Proofs.QEventX86_64Concurrency
import Proofs.MplexHeaderX86_64Concurrency

namespace Libp2p.QClose.X86_64

open X86
open MplexHeader (Span)
open VarintLength.X86_64 (RelatedPatch ReadEq StateEq may_readN writeN_commute)

set_option linter.unusedSimpArgs false

-- Refer to the checked generic machine-step lemmas in the previously pinned modules.
macro "mplexLocal " decl:ident : term => do
  let pre := Lean.Name.num `_private.Proofs.MplexHeaderX86_64Concurrency 0
  pure (Lean.mkIdent (pre ++ `Libp2p.MplexHeader.X86_64 ++ decl.getId))

macro "qeventLocalStep" : term => do
  let pre := Lean.Name.num `_private.Proofs.QEventX86_64Concurrency 0
  pure (Lean.mkIdent (pre ++ `Libp2p.QEvent.X86_64.step_replay))

private theorem peer_load {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (running : s.ms = none) (dst src : GPR) (d : Val) (n : Nat)
    (away : ∀ j < 8, s.regs.get src + d + BitVec.ofNat 64 j ≠ a) :
    let i : Instr := ⟨.mov .q (.reg dst) (.mem {base := some src, disp := d}), n⟩
    RelatedPatch (step i s) (step i t) a b := by
  let m := t.mem
  have same : m.readSize .q (s.regs.get src + d) = s.mem.readSize .q (s.regs.get src + d) := by
    apply may_readN
    intro j hj
    rw [related.2, Mem.read_write_ne _ _ _ _ (away j hj)]
  simp only
  rw [related.1]
  have preserved :
      step ⟨.mov .q (.reg dst) (.mem {base := some src, disp := d}), n⟩ {s with mem := m} =
        {step ⟨.mov .q (.reg dst) (.mem {base := some src, disp := d}), n⟩ s with mem := m} := by
    simp only [Regs.get] at same
    simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
      Ea.addr, Ea.offset, Regs.get, Value.writeView, same]
  rw [preserved]
  refine ⟨rfl, ?_⟩
  change ReadEq m ((step ⟨.mov .q (.reg dst) (.mem {base := some src, disp := d}), n⟩ s).mem.write a b)
  rw [(load_word s running dst src d n).2.1]
  exact related.2

private theorem peer_store {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (running : s.ms = none) (ea : Ea)
    (plain : ea.lock = false) (word : Val) (src : Operand) (width : Nat)
    (source : ∀ m, ({s with mem := m} : Cpu).readOperand .q (s.rip + BitVec.ofNat 64 width) src = word)
    (nomem : src.isMem = false)
    (away : ∀ i < 8, ea.addr s (s.rip + BitVec.ofNat 64 width) + BitVec.ofNat 64 i ≠ a) :
    let i : Instr := ⟨.mov .q (.mem ea) src, width⟩
    RelatedPatch (step i s) (step i t) a b := by
  let m := t.mem
  rw [related.1]
  simp only
  have memory : ReadEq m (s.mem.write a b) := related.2
  have run (m : Mem) : step ⟨.mov .q (.mem ea) src, width⟩ {s with mem := m} =
      {s with
        rip := s.rip + BitVec.ofNat 64 width,
        mem := m.writeSize .q (ea.addr s (s.rip + BitVec.ofNat 64 width)) word} := by
    have mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
    have unlocked : src.locked = false := by
      cases src <;> simp [Operand.isMem, Operand.locked] at nomem ⊢
    have wf : wellFormed2 (.mem ea) src = true := by simp [wellFormed2, nomem, show (Operand.mem ea).isMem = true from rfl]
    simp [step, Cpu.stopped, Op.lockIllegal, running, wf, unlocked, show (Operand.mem ea).locked = ea.lock from rfl,
      plain, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset, source, Size.mask,
      Value.trunc, mask]
    have v := source m
    rw [running] at v
    rw [v]
    cases ea.seg <;> rfl
  have origin : {s with mem := s.mem} = s := rfl
  rw [← origin, run, run]
  exact ⟨rfl, writeN_commute memory _ _ 8 (fun i hi hit => away i hi hit.symm)⟩

private theorem peer_simple {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (running : s.ms = none) :
    ∀ (site : Fin 17), site.val = 6 ∨ site.val = 7 ∨ site.val = 9 ∨ site.val = 10 →
      RelatedPatch (step instructions[site.val]! s) (step instructions[site.val]! t) a b := by
  intro ⟨i, bound⟩ which
  rw [related.1]
  rcases which with rfl | rfl | rfl | rfl
  · simp [instructions, sites, step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.get]
    exact ⟨rfl, related.2⟩
  · simp [instructions, sites, step, Cpu.stopped, Op.lockIllegal, running, Cpu.setReg,
      Cpu.setRip, Ea.offset, Regs.get]
    exact ⟨rfl, related.2⟩
  · rw [show instructions[9]! = (⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ : Instr) from rfl,
      Peer.X86_64.test_rax s running, Peer.X86_64.test_rax {s with mem := t.mem} running]
    exact ⟨rfl, related.2⟩
  · change RelatedPatch (step (⟨.jcc .ne 20, 2⟩ : Instr) s)
      (step (⟨.jcc .ne 20, 2⟩ : Instr) {s with mem := t.mem}) a b
    cases zf : s.flags.zf <;> cases target : canonical (s.rip + 2#64 + 20#64) <;>
      simp [step, Cpu.stopped, Op.lockIllegal, running, Cc.eval, zf, Cpu.setRipChecked,
        Cpu.setRip, Cpu.halt, target] <;> exact ⟨rfl, related.2⟩

set_option maxHeartbeats 8000000 in
private theorem instruction_patch {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (running : s.ms = none) (site : Fin 17)
    (apart : EventSafe (observation s instructions[site.val]!) a) :
    RelatedPatch (step instructions[site.val]! s) (step instructions[site.val]! t) a b := by
  obtain ⟨i, bound⟩ := site
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (mplexLocal peer_neutral) related running .rsp false 40
  · apply peer_load related running .rcx .rsi 0 3
    apply apart false _ 8
    simp [observation, QEvent.X86_64.observation, instructions, sites,
      YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get]
  · apply (mplexLocal peer_spill) related running .rdi 24 5
    intro j jn
    exact (apart true (s.regs.rsp + 24#64) 8 (by
      simp [observation, QEvent.X86_64.observation, instructions, sites,
        YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get]) j jn).symm
  · apply (mplexLocal peer_spill) related running .rcx 32 5
    intro j jn
    exact (apart true (s.regs.rsp + 32#64) 8 (by
      simp [observation, QEvent.X86_64.observation, instructions, sites,
        YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get]) j jn).symm
  · apply peer_store related running {base := some .rsp, disp := 0} rfl 7 (.imm 7) 8
      (by intro m; rfl) rfl
    apply apart true _ 8
    simp [observation, QEvent.X86_64.observation, instructions, sites,
        YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get]
  · apply peer_store related running {base := some .rsp, disp := 8} rfl 32 (.imm 32) 9
      (by intro m; rfl) rfl
    apply apart true _ 8
    simp [observation, QEvent.X86_64.observation, instructions, sites,
        YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get]
  · exact peer_simple related running 6 (by decide)
  · exact peer_simple related running 7 (by decide)
  · apply (mplexLocal peer_call) related running (-127)
    intro j jn
    exact (apart true (s.regs.rsp - 8#64) 8 List.mem_cons_self j jn).symm
  · exact peer_simple related running 9 (by decide)
  · exact peer_simple related running 10 (by decide)
  · apply peer_load related running .rdx .rsp 16 5
    apply apart false _ 8
    simp [observation, QEvent.X86_64.observation, instructions, sites,
        YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get]
  · apply peer_load related running .rcx .rsp 24 5
    apply apart false _ 8
    simp [observation, QEvent.X86_64.observation, instructions, sites,
        YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get]
  · apply peer_load related running .r8 .rsp 32 5
    apply apart false _ 8
    simp [observation, QEvent.X86_64.observation, instructions, sites,
        YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get]
  · apply peer_store related running {base := some .rcx, index := some .rdx, disp := 16}
      rfl s.regs.r8 (.reg .r8) 5 (by intro m; simp [Cpu.readOperand, Cpu.getReg, Regs.get]) rfl
    apply apart true _ 8
    simp [observation, QEvent.X86_64.observation, instructions, sites,
      YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess]
  · exact (mplexLocal peer_neutral) related running .rsp true 40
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

private theorem observation_mem (s : Cpu) (m : Mem) (inst : Instr) :
    observation {s with mem := m} inst = observation s inst := by
  cases inst with
  | mk op width => cases op <;> rfl

theorem Step.patch {base : Val} {s after patched : Cpu} {event : Event}
    {a : Val} {b : BitVec 8} (current : Step base s after event)
    (related : RelatedPatch s patched a b) (code : CodeSafe base a) (data : EventSafe event a) :
    ∃ next, Step base patched next event ∧ RelatedPatch after next a b := by
  cases current with
  | caller site running pc fetched =>
    have running' : patched.ms = none := (congrArg Cpu.ms related.1).trans running
    have pc' := (congrArg Cpu.rip related.1).trans pc
    have fetched' := (fetch_peer related code.1).trans fetched
    have observed : observation patched instructions[site.val]! =
        observation s instructions[site.val]! := by rw [related.1, observation_mem]
    refine ⟨step instructions[site.val]! patched, ?_, instruction_patch related running site data⟩
    rw [← observed]
    exact .caller site running' pc' fetched'
  | callee mapped step =>
    obtain ⟨next, ran, h⟩ := qeventLocalStep step related
      (fun i lt hit => code.2 ⟨i, lt, hit.symm⟩) data
    exact ⟨next, .callee mapped ran, h⟩

end Libp2p.QClose.X86_64
