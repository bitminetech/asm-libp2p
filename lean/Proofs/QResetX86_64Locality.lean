import Proofs.QResetX86_64Return
import Proofs.QEventX86_64Concurrency
import Proofs.MplexHeaderX86_64Concurrency
import Proofs.VarintLengthX86_64Concurrency

namespace Libp2p.QReset.X86_64
open X86
open Libp2p.VarintLength.X86_64 (ReadEq RelatedPatch StateEq applyStateWrites may_readN
  writeN_commute readEq_patch return_mem_change applyStateWrites_append)

private theorem read_peer {s : Cpu} {m : Mem} {a : Val} {b : BitVec 8}
    (memory : ReadEq m (s.mem.write a b)) (size : Size) (address : Val)
    (apart : ∀ i < size.bytes, address + BitVec.ofNat 64 i ≠ a) :
    m.readSize size address = s.mem.readSize size address := by
  apply may_readN
  intro i inside
  rw [memory, Mem.read_write_ne _ _ _ _ (apart i inside)]

private theorem return_peer {s : Cpu} {m : Mem} {a : Val} {b : BitVec 8}
    (memory : ReadEq m (s.mem.write a b)) (running : s.ms = none)
    (apart : ∀ i < 8, s.regs.rsp + BitVec.ofNat 64 i ≠ a) :
    RelatedPatch (step ⟨.ret, 1⟩ s) (step ⟨.ret, 1⟩ {s with mem := m}) a b := by
  rw [return_mem_change s m running (read_peer memory .q _ apart)]
  have same : (step ⟨.ret, 1⟩ s).mem = s.mem := by
    simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.readMem, Cpu.setReg, Regs.get, Cpu.halt]
    split <;> rfl
  exact ⟨rfl, by change ReadEq m ((step ⟨.ret, 1⟩ s).mem.write a b); rw [same]; exact memory⟩


open MplexHeader (Span)
open QEvent.X86_64 (load store)
variable [placement : Placement]

macro "qevent_step_replay" : term =>
  pure (Lean.mkIdent ((Lean.Name.num `_private.Proofs.QEventX86_64Concurrency 0) ++ `Libp2p.QEvent.X86_64.step_replay))

macro "peer_call" : term =>
  pure (Lean.mkIdent ((Lean.Name.num `_private.Proofs.MplexHeaderX86_64Concurrency 0) ++ `Libp2p.MplexHeader.X86_64.peer_call))

private theorem plain_effect (s : Cpu) (i : Fin 17) (running : s.ms = none)
    (notCall : i.val ≠ 8) (notReturn : i.val ≠ 16) : step instructions[i.val]! s = effect i s :=
  instruction_effect i s running (fun idx => False.elim (notCall idx))
    (fun idx => False.elim (notReturn idx))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
set_option linter.unusedSimpArgs false in
private theorem instruction_patch {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (running : s.ms = none) (i : Fin 17)
    (apart : ∀ write address n, (write, address, n) ∈ (observed s instructions[i.val]!).2 →
      ∀ j < n, address + BitVec.ofNat 64 j ≠ a) :
    RelatedPatch (step instructions[i.val]! s) (step instructions[i.val]! t) a b := by
  let m := t.mem
  have memory : ReadEq m (s.mem.write a b) := related.2
  rw [related.1]
  obtain ⟨i, bound⟩ := i
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change RelatedPatch (step instructions[(0 : Fin 17).val]! s)
      (step instructions[(0 : Fin 17).val]! {s with mem := m}) a b
    erw [plain_effect s 0 running (by decide) (by decide),
      plain_effect {s with mem := m} 0 running (by decide) (by decide)]
    exact ⟨rfl, memory⟩
  · change RelatedPatch (step instructions[(1 : Fin 17).val]! s)
      (step instructions[(1 : Fin 17).val]! {s with mem := m}) a b
    erw [plain_effect s 1 running (by decide) (by decide),
      plain_effect {s with mem := m} 1 running (by decide) (by decide)]
    have same := read_peer memory .q (s.regs.rsi) (apart false _ 8 (by simp [observed, instructions, sites, setup, finish, show (1 : Fin 17).val = 1 from rfl,
        QEvent.X86_64.observation, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get,
        List.getElem_cons_succ, List.getElem_cons_zero]))
    refine ⟨?_, memory⟩
    simp only [effect, load, Cpu.setRip, Cpu.setReg]
    erw [same] <;> rfl
  · change RelatedPatch (step instructions[(2 : Fin 17).val]! s)
      (step instructions[(2 : Fin 17).val]! {s with mem := m}) a b
    erw [plain_effect s 2 running (by decide) (by decide),
      plain_effect {s with mem := m} 2 running (by decide) (by decide)]
    refine ⟨rfl, writeN_commute memory _ _ 8 ?_⟩
    intro j bound hit
    exact apart true (s.regs.rsp + 56#64) 8 (by simp [observed, instructions, sites, setup, finish, show (2 : Fin 17).val = 2 from rfl,
        QEvent.X86_64.observation, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get,
        List.getElem_cons_succ, List.getElem_cons_zero]) j bound hit.symm
  · change RelatedPatch (step instructions[(3 : Fin 17).val]! s)
      (step instructions[(3 : Fin 17).val]! {s with mem := m}) a b
    erw [plain_effect s 3 running (by decide) (by decide),
      plain_effect {s with mem := m} 3 running (by decide) (by decide)]
    refine ⟨rfl, writeN_commute memory _ _ 8 ?_⟩
    intro j bound hit
    exact apart true (s.regs.rsp + 64#64) 8 (by simp [observed, instructions, sites, setup, finish, show (3 : Fin 17).val = 3 from rfl,
        QEvent.X86_64.observation, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get,
        List.getElem_cons_succ, List.getElem_cons_zero]) j bound hit.symm
  · change RelatedPatch (step instructions[(4 : Fin 17).val]! s)
      (step instructions[(4 : Fin 17).val]! {s with mem := m}) a b
    erw [plain_effect s 4 running (by decide) (by decide),
      plain_effect {s with mem := m} 4 running (by decide) (by decide)]
    refine ⟨rfl, writeN_commute memory _ _ 8 ?_⟩
    intro j bound hit
    exact apart true (s.regs.rsp + 32#64) 8 (by simp [observed, instructions, sites, setup, finish, show (4 : Fin 17).val = 4 from rfl,
        QEvent.X86_64.observation, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get,
        List.getElem_cons_succ, List.getElem_cons_zero]) j bound hit.symm
  · change RelatedPatch (step instructions[(5 : Fin 17).val]! s)
      (step instructions[(5 : Fin 17).val]! {s with mem := m}) a b
    erw [plain_effect s 5 running (by decide) (by decide),
      plain_effect {s with mem := m} 5 running (by decide) (by decide)]
    refine ⟨rfl, writeN_commute memory _ _ 8 ?_⟩
    intro j bound hit
    exact apart true (s.regs.rsp + 40#64) 8 (by simp [observed, instructions, sites, setup, finish, show (5 : Fin 17).val = 5 from rfl,
        QEvent.X86_64.observation, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get,
        List.getElem_cons_succ, List.getElem_cons_zero]) j bound hit.symm
  · change RelatedPatch (step instructions[(6 : Fin 17).val]! s)
      (step instructions[(6 : Fin 17).val]! {s with mem := m}) a b
    erw [plain_effect s 6 running (by decide) (by decide),
      plain_effect {s with mem := m} 6 running (by decide) (by decide)]
    exact ⟨rfl, memory⟩
  · change RelatedPatch (step instructions[(7 : Fin 17).val]! s)
      (step instructions[(7 : Fin 17).val]! {s with mem := m}) a b
    erw [plain_effect s 7 running (by decide) (by decide),
      plain_effect {s with mem := m} 7 running (by decide) (by decide)]
    exact ⟨rfl, memory⟩
  · change RelatedPatch (step instructions[(8 : Fin 17).val]! s)
      (step instructions[(8 : Fin 17).val]! {s with mem := m}) a b
    have updated : RelatedPatch s {s with mem := m} a b := ⟨rfl, memory⟩
    exact peer_call updated running callDelta
      (fun j bound hit => apart true _ 8 List.mem_cons_self j bound hit.symm)
  · change RelatedPatch (step instructions[(9 : Fin 17).val]! s)
      (step instructions[(9 : Fin 17).val]! {s with mem := m}) a b
    erw [plain_effect s 9 running (by decide) (by decide),
      plain_effect {s with mem := m} 9 running (by decide) (by decide)]
    exact ⟨rfl, memory⟩
  · change RelatedPatch (step instructions[(10 : Fin 17).val]! s)
      (step instructions[(10 : Fin 17).val]! {s with mem := m}) a b
    erw [plain_effect s 10 running (by decide) (by decide),
      plain_effect {s with mem := m} 10 running (by decide) (by decide)]
    change RelatedPatch (if Cc.eval .ne s.flags then _ else _)
      (if Cc.eval .ne s.flags then _ else _) a b
    cases flag : Cc.eval .ne s.flags <;> simp only [flag, Bool.false_eq_true, if_false, if_true]
    · exact ⟨rfl, memory⟩
    · cases ok : canonical (s.rip + 2 + 19) <;>
        simp only [Cpu.setRipChecked, Cpu.halt, running, ok, Bool.false_eq_true, if_false, if_true] <;>
        exact ⟨rfl, memory⟩
  · change RelatedPatch (step instructions[(11 : Fin 17).val]! s)
      (step instructions[(11 : Fin 17).val]! {s with mem := m}) a b
    erw [plain_effect s 11 running (by decide) (by decide),
      plain_effect {s with mem := m} 11 running (by decide) (by decide)]
    have same := read_peer memory .q (s.regs.rsp + 56#64) (apart false _ 8 (by simp [observed, instructions, sites, setup, finish, show (11 : Fin 17).val = 11 from rfl,
        QEvent.X86_64.observation, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get,
        List.getElem_cons_succ, List.getElem_cons_zero]))
    refine ⟨?_, memory⟩
    simp only [effect, load, Cpu.setRip, Cpu.setReg]
    erw [same] <;> rfl
  · change RelatedPatch (step instructions[(12 : Fin 17).val]! s)
      (step instructions[(12 : Fin 17).val]! {s with mem := m}) a b
    erw [plain_effect s 12 running (by decide) (by decide),
      plain_effect {s with mem := m} 12 running (by decide) (by decide)]
    have same := read_peer memory .q (s.regs.rsp + 48#64) (apart false _ 8 (by simp [observed, instructions, sites, setup, finish, show (12 : Fin 17).val = 12 from rfl,
        QEvent.X86_64.observation, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get,
        List.getElem_cons_succ, List.getElem_cons_zero]))
    refine ⟨?_, memory⟩
    simp only [effect, load, Cpu.setRip, Cpu.setReg]
    erw [same] <;> rfl
  · change RelatedPatch (step instructions[(13 : Fin 17).val]! s)
      (step instructions[(13 : Fin 17).val]! {s with mem := m}) a b
    erw [plain_effect s 13 running (by decide) (by decide),
      plain_effect {s with mem := m} 13 running (by decide) (by decide)]
    have same := read_peer memory .q (s.regs.rsp + 64#64) (apart false _ 8 (by simp [observed, instructions, sites, setup, finish, show (13 : Fin 17).val = 13 from rfl,
        QEvent.X86_64.observation, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get,
        List.getElem_cons_succ, List.getElem_cons_zero]))
    refine ⟨?_, memory⟩
    simp only [effect, load, Cpu.setRip, Cpu.setReg]
    erw [same] <;> rfl
  · change RelatedPatch (step instructions[(14 : Fin 17).val]! s)
      (step instructions[(14 : Fin 17).val]! {s with mem := m}) a b
    erw [plain_effect s 14 running (by decide) (by decide),
      plain_effect {s with mem := m} 14 running (by decide) (by decide)]
    refine ⟨rfl, writeN_commute memory _ _ 8 ?_⟩
    intro j bound hit
    exact apart true (s.regs.rcx + 16#64) 8 (by simp [observed, instructions, sites, setup, finish, show (14 : Fin 17).val = 14 from rfl,
        QEvent.X86_64.observation, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get,
        List.getElem_cons_succ, List.getElem_cons_zero]) j bound hit.symm
  · change RelatedPatch (step instructions[(15 : Fin 17).val]! s)
      (step instructions[(15 : Fin 17).val]! {s with mem := m}) a b
    erw [plain_effect s 15 running (by decide) (by decide),
      plain_effect {s with mem := m} 15 running (by decide) (by decide)]
    exact ⟨rfl, memory⟩
  · change RelatedPatch (step instructions[(16 : Fin 17).val]! s)
      (step instructions[(16 : Fin 17).val]! {s with mem := m}) a b
    exact return_peer memory running (apart false _ 8 List.mem_cons_self)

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
    observed {s with mem := m} inst = observed s inst := by
  cases inst with
  | mk op width =>
    cases op <;> try rfl

theorem Step.patch {base : Val} {s after patched : Cpu} {event : Event}
    {a : Val} {b : BitVec 8} (current : Step base s after event)
    (related : RelatedPatch s patched a b) (code : ¬ Span base image.length a ∧ ¬ Span (leaf base) QEvent.X86_64.image.length a)
    (data : ∀ write address n, (write, address, n) ∈ event.2 →
      ∀ i < n, address + BitVec.ofNat 64 i ≠ a) :
    ∃ next, Step base patched next event ∧ RelatedPatch after next a b := by
  cases current with
  | wrapper site running pc fetched =>
    have running' : patched.ms = none := (congrArg Cpu.ms related.1).trans running
    have pc' := (congrArg Cpu.rip related.1).trans pc
    have fetched' := (fetch_peer related code.1).trans fetched
    have same : observed patched instructions[site.val]! = observed s instructions[site.val]! := by
      rw [related.1, observation_mem]
    refine ⟨step instructions[site.val]! patched, ?_, instruction_patch related running site data⟩
    rw [← same]
    exact .wrapper site running' pc' fetched'
  | callee mapped step =>
    obtain ⟨next, ran, h⟩ := qevent_step_replay step related
      (fun i lt hit => code.2 ⟨i, lt, hit.symm⟩) data
    exact ⟨next, .callee mapped ran, h⟩

end Libp2p.QReset.X86_64
