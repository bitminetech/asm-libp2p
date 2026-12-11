import Proofs.PeerX86_64Execution
import Proofs.MplexHeaderX86_64Concurrency
import Proofs.SlotX86_64Concurrency

namespace Libp2p.Peer.X86_64

open X86
open ConnHandle.X86_64 (load_word set_descriptor)
open MplexHeader (Span)
open VarintLength.X86_64 (RelatedPatch ReadEq StateEq may_readN writeN_commute)

variable [placement : Placement]

set_option linter.unusedSimpArgs false

-- Refer to the checked generic machine-step lemmas in the previously pinned modules.
macro "mplexLocal " decl:ident : term => do
  let pre := Lean.Name.num `_private.Proofs.MplexHeaderX86_64Concurrency 0
  pure (Lean.mkIdent (pre ++ `Libp2p.MplexHeader.X86_64 ++ decl.getId))

macro "slotLocalStep" : term => do
  let pre := Lean.Name.num `_private.Proofs.SlotX86_64Concurrency 0
  pure (Lean.mkIdent (pre ++ `Libp2p.Slot.X86_64.step_replay))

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
private theorem register_move {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (running : s.ms = none) (src dst : GPR) :
    let i : Instr := ⟨.mov .q (.reg dst) (.reg src), 3⟩
    RelatedPatch (step i s) (step i t) a b := by
  simp only
  rw [related.1]
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip]
  exact ⟨rfl, related.2⟩

omit placement in
private theorem immediate_store {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (running : s.ms = none)
    (apart : ∀ j < 8, s.regs.rsp + 48#64 + BitVec.ofNat 64 j ≠ a) :
    let i : Instr := ⟨.mov .q (.mem {base := some .rsp, disp := 48#64}) (.imm 184#64), 9⟩
    RelatedPatch (step i s) (step i t) a b := by
  simp only
  rw [related.1]
  refine ⟨?_, ?_⟩
  · simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip]
  · change ReadEq _ _
    rw [(stride_word s running).2.1, (stride_word {s with mem := t.mem} running).2.1]
    exact writeN_commute related.2 _ _ 8 (fun j hj eq => apart j hj eq.symm)

omit placement in
private theorem descriptor_patch {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (running : s.ms = none) (r : GPR) (d : Val) :
    let i := (⟨.lea .q r {base := some .rsp, disp := d}, 5⟩ : Instr)
    RelatedPatch (step i s) (step i t) a b := by
  simp only
  rw [related.1]
  refine ⟨by simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.setReg, Cpu.setRip, Ea.offset, Regs.get],
    ?_⟩
  simpa [step, Cpu.stopped, Op.lockIllegal, running, Cpu.setReg, Cpu.setRip, Ea.offset, Regs.get] using related.2

omit placement in
private theorem finish_load_patch {s t : Cpu} {a : Val} {b : BitVec 8}
    (h : RelatedPatch s t a b) (r : GPR) (d : Val)
    (safe : ∀ j < 8, s.regs.rsp + d + BitVec.ofNat 64 j ≠ a) :
    RelatedPatch (loadFinish s r d) (loadFinish t r d) a b := by
  have same : t.mem.readSize .q (s.regs.rsp + d) = s.mem.readSize .q (s.regs.rsp + d) := by
    apply may_readN
    intro j hj
    rw [h.2, Mem.read_write_ne _ _ _ _ (safe j hj)]
  rw [h.1] at same ⊢
  exact ⟨by simp [loadFinish, Cpu.setReg, Cpu.setRip, same], h.2⟩

omit placement in
private theorem gate_read_patch {s t : Cpu} {a : Val} {b : BitVec 8}
    (h : RelatedPatch s t a b)
    (safe : ∀ j < 4, s.regs.rcx + 4#64 + BitVec.ofNat 64 j ≠ a) :
    RelatedPatch (compareState s) (compareState t) a b := by
  have same : t.mem.readSize .d (s.regs.rcx + 4#64) = s.mem.readSize .d (s.regs.rcx + 4#64) := by
    apply may_readN
    intro j hj
    rw [h.2, Mem.read_write_ne _ _ _ _ (safe j hj)]
  rw [h.1] at same ⊢
  exact ⟨by simp [compareState, Cpu.setFlags, Cpu.setRip, same], h.2⟩

set_option maxHeartbeats 4000000 in
private theorem instruction_patch {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (running : s.ms = none) (site : Fin 25)
    (apart : PeerSafe (observation s instructions[site.val]!) a) :
    RelatedPatch (step instructions[site.val]! s) (step instructions[site.val]! t) a b := by
  have runningT : t.ms = none := by rw [related.1]; exact running
  obtain ⟨i, bound⟩ := site
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (mplexLocal peer_neutral) related running .rsp false 88
  · apply (mplexLocal peer_spill) related running .rdi 56 5
    intro j jn
    exact (apart true (s.regs.rsp + 56#64) 8 (by simp [observation, Slot.X86_64.observation, instructions, sites, setup,
      YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get]) j jn).symm
  · apply (mplexLocal peer_spill) related running .rdx 64 5
    intro j jn
    exact (apart true (s.regs.rsp + 64#64) 8 (by simp [observation, Slot.X86_64.observation, instructions, sites, setup,
      YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get]) j jn).symm
  · exact register_move related running .rsi .rdx
  · apply peer_load related running .rdi 1328 7
    apply apart false _ 8
    simp [observation, Slot.X86_64.observation, instructions, sites, setup,
      YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
      Ea.addr, Ea.offset, Regs.get]
  · apply (mplexLocal peer_spill) related running .rax 32 5
    intro j jn
    apply Ne.symm
    apply apart true (s.regs.rsp + 32#64) 8 _ j jn
    simp [observation, Slot.X86_64.observation, instructions, sites, setup,
      YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
      Ea.addr, Ea.offset, Regs.get]
  · apply peer_load related running .rdi 1336 7
    apply apart false _ 8
    simp [observation, Slot.X86_64.observation, instructions, sites, setup,
      YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
      Ea.addr, Ea.offset, Regs.get]
  · apply (mplexLocal peer_spill) related running .rax 40 5
    intro j jn
    apply Ne.symm
    apply apart true (s.regs.rsp + 40#64) 8 _ j jn
    simp [observation, Slot.X86_64.observation, instructions, sites, setup,
      YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
      Ea.addr, Ea.offset, Regs.get]
  · apply immediate_store related running
    apply apart true _ 8
    simp [observation, Slot.X86_64.observation, instructions, sites, setup,
      YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
      Ea.addr, Ea.offset, Regs.get]
  · exact descriptor_patch related running .rsi 32
  · exact descriptor_patch related running .rcx 72
  · apply (mplexLocal peer_call) related running callDelta
    intro j jn
    exact (apart true (s.regs.rsp - 8#64) 8 List.mem_cons_self j jn).symm
  · change RelatedPatch (step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 72}), 5⟩ s) (step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 72}), 5⟩ t) a b
    simp only [Fin.val_mk] at apart
    rw [load_finish _ running, load_finish _ runningT]
    apply finish_load_patch related
    exact apart false _ 8 (by simp [observation, Slot.X86_64.observation, instructions, sites, setup, finish,
      YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get])
  · change RelatedPatch (step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ s) (step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ t) a b
    rw [test_rax _ running, test_rax _ runningT, related.1]
    exact ⟨by simp [testRax, Cpu.undefBit, Cpu.setFlags, Cpu.setRip], related.2⟩
  · change RelatedPatch (step ⟨.jcc .e 18, 2⟩ s) (step ⟨.jcc .e 18, 2⟩ t) a b
    rw [branch_absent _ running, branch_absent _ runningT, related.1]
    split
    · unfold Cpu.setRipChecked
      split <;> simp only [Cpu.halt, running] <;> exact ⟨rfl, related.2⟩
    · exact ⟨rfl, related.2⟩
  · change RelatedPatch (step ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 56}), 5⟩ s) (step ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 56}), 5⟩ t) a b
    simp only [Fin.val_mk] at apart
    rw [load_finish _ running, load_finish _ runningT]
    apply finish_load_patch related
    exact apart false _ 8 (by simp [observation, Slot.X86_64.observation, instructions, sites, setup, finish,
      YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get])
  · change RelatedPatch (step ⟨.bin .add .q (.reg .rcx) (.reg .rax), 3⟩ s) (step ⟨.bin .add .q (.reg .rcx) (.reg .rax), 3⟩ t) a b
    rw [add_rax _ running, add_rax _ runningT, related.1]
    exact ⟨by simp [addRax, Cpu.setReg, Cpu.setFlags, Cpu.setRip], related.2⟩
  · change RelatedPatch (step ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩ s) (step ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩ t) a b
    rw [zero_finish _ running .rdx, zero_finish _ runningT .rdx, related.1]
    exact ⟨by simp [zeroFinish, Cpu.undefBit, Cpu.setFlags, Cpu.setReg, Cpu.setRip], related.2⟩
  · change RelatedPatch (step ⟨.bin .cmp .d (.mem {base := some .rcx, disp := 4}) (.imm 1), 4⟩ s) (step ⟨.bin .cmp .d (.mem {base := some .rcx, disp := 4}) (.imm 1), 4⟩ t) a b
    rw [cmp_state _ running, cmp_state _ runningT]
    exact gate_read_patch related (apart false _ 4 (by simp [observation, instructions, sites, setup, finish, YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get]))
  · change RelatedPatch (step ⟨.cmov .ne .q .rax (.reg .rdx), 4⟩ s) (step ⟨.cmov .ne .q .rax (.reg .rdx), 4⟩ t) a b
    rw [select_state _ running, select_state _ runningT, related.1]
    exact ⟨by simp [selectState, Cpu.setReg, Cpu.setRip], related.2⟩
  · change RelatedPatch (step ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 64}), 5⟩ s) (step ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 64}), 5⟩ t) a b
    simp only [Fin.val_mk] at apart
    rw [load_finish _ running, load_finish _ runningT]
    apply finish_load_patch related
    exact apart false _ 8 (by simp [observation, Slot.X86_64.observation, instructions, sites, setup, finish,
      YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get])
  · change RelatedPatch (step ⟨.mov .q (.mem {base := some .rdx}) (.reg .rax), 3⟩ s) (step ⟨.mov .q (.mem {base := some .rdx}) (.reg .rax), 3⟩ t) a b
    rw [store_result _ running, store_result _ runningT, related.1]
    refine ⟨rfl, ?_⟩
    exact writeN_commute related.2 _ _ 8 (fun j hj eq => apart true _ 8 (by simp [observation, Slot.X86_64.observation, instructions, sites, setup, finish,
      YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get]) j hj eq.symm)
  · change RelatedPatch (step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s) (step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ t) a b
    rw [zero_finish _ running .rax, zero_finish _ runningT .rax, related.1]
    exact ⟨by simp [zeroFinish, Cpu.undefBit, Cpu.setFlags, Cpu.setReg, Cpu.setRip], related.2⟩
  · exact (mplexLocal peer_neutral) related running .rsp true 88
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

theorem Step.patch {base : Val} {s after patched : Cpu} {event : Slot.X86_64.Event}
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
    obtain ⟨next, ran, h⟩ := slotLocalStep step related
      (fun i lt hit => code.2 ⟨i, lt, hit.symm⟩) data
    exact ⟨next, .callee mapped ran, h⟩

end Libp2p.Peer.X86_64
