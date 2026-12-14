import Proofs.QAckedX86_64Return
import Proofs.QAckedX86_64LeafPatch

namespace Libp2p.QAcked.X86_64

open X86
open MplexHeader (Span)
open VarintLength.X86_64 (ReadEq RelatedPatch may_readN writeN_commute return_mem_change)

variable [placement : Placement]

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 5000000

omit placement in
private theorem read_peer {s : Cpu} {m : Mem} {a : Val} {b : BitVec 8}
    (memory : ReadEq m (s.mem.write a b)) (p : Val) (apart : ¬ Span p 8 a) :
    m.readSize .q p = s.mem.readSize .q p := by
  apply may_readN
  intro i hi
  rw [memory, Mem.read_write_ne _ _ _ _ (fun eq => apart ⟨i, hi, eq.symm⟩)]

omit placement in
private theorem push_patch {s : Cpu} {m : Mem} {a : Val} {b : BitVec 8}
    (live : s.ms = none) (memory : ReadEq m (s.mem.write a b)) (r : GPR) (len : Nat)
    (safe : PeerSafe (observed s ⟨.push .q (.reg r), len⟩) a) :
    RelatedPatch (step ⟨.push .q (.reg r), len⟩ s)
      (step ⟨.push .q (.reg r), len⟩ {s with mem := m}) a b := by
  rw [push_step s live, push_step {s with mem := m} live]
  exact ⟨rfl, writeN_commute memory _ _ _ (fun i hi eq =>
    safe true _ _ List.mem_cons_self ⟨i, hi, eq⟩)⟩

omit placement in
private theorem pop_patch {s : Cpu} {m : Mem} {a : Val} {b : BitVec 8}
    (live : s.ms = none) (memory : ReadEq m (s.mem.write a b)) (r : GPR) (len : Nat) (general : r ≠ .rsp)
    (safe : PeerSafe (observed s ⟨.pop .q (.reg r), len⟩) a) :
    RelatedPatch (step ⟨.pop .q (.reg r), len⟩ s)
      (step ⟨.pop .q (.reg r), len⟩ {s with mem := m}) a b := by
  have word := read_peer memory s.regs.rsp (safe false _ _ List.mem_cons_self)
  rw [pop_word s live r len general, pop_word {s with mem := m} live r len general]
  refine ⟨?_, memory⟩
  simp only [Cpu.setRip]
  erw [word]

omit placement in
private theorem load_patch {s : Cpu} {m : Mem} {a : Val} {b : BitVec 8}
    (live : s.ms = none) (memory : ReadEq m (s.mem.write a b)) (r p : GPR) (d : Val) (len : Nat)
    (safe : PeerSafe (observed s ⟨.mov .q (.reg r) (.mem {base := some p, disp := d}), len⟩) a) :
    RelatedPatch (step ⟨.mov .q (.reg r) (.mem {base := some p, disp := d}), len⟩ s)
      (step ⟨.mov .q (.reg r) (.mem {base := some p, disp := d}), len⟩ {s with mem := m}) a b := by
  have word := read_peer memory (s.regs.get p + d) (safe false _ _ (by
    simp [observed, QStreamOf.X86_64.observation, YamuxHeader.X86_64.candidateDataAccess,
      YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset]))
  rw [load_word s live, load_word {s with mem := m} live]
  refine ⟨?_, memory⟩
  simp only [Cpu.setRip]
  erw [word]

omit placement in
private theorem store_patch {s : Cpu} {m : Mem} {a : Val} {b : BitVec 8}
    (live : s.ms = none) (memory : ReadEq m (s.mem.write a b)) (p r : GPR) (d : Val) (len : Nat)
    (safe : PeerSafe (observed s ⟨.mov .q (.mem {base := some p, disp := d}) (.reg r), len⟩) a) :
    RelatedPatch (step ⟨.mov .q (.mem {base := some p, disp := d}) (.reg r), len⟩ s)
      (step ⟨.mov .q (.mem {base := some p, disp := d}) (.reg r), len⟩ {s with mem := m}) a b := by
  have away := safe true (s.regs.get p + d) 8 (by
    simp [observed, QStreamOf.X86_64.observation, YamuxHeader.X86_64.candidateDataAccess,
      YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset])
  rw [store_word s live, store_word {s with mem := m} live]
  exact ⟨rfl, writeN_commute memory _ _ _ (fun i hi eq => away ⟨i, hi, eq⟩)⟩

omit placement in
private theorem call_patch {s : Cpu} {m : Mem} {a : Val} {b : BitVec 8}
    (live : s.ms = none) (memory : ReadEq m (s.mem.write a b)) (d : Val)
    (safe : PeerSafe (observed s ⟨.call (.rel d), 5⟩) a) :
    RelatedPatch (step ⟨.call (.rel d), 5⟩ s)
      (step ⟨.call (.rel d), 5⟩ {s with mem := m}) a b := by
  by_cases target : canonical (s.rip + 5#64 + d) = true
  · rw [execute_call s live d target, execute_call {s with mem := m} live d target]
    exact ⟨rfl, writeN_commute memory _ _ _ (fun i hi eq =>
      safe true _ _ List.mem_cons_self ⟨i, hi, eq⟩)⟩
  · simp [step, Cpu.stopped, Op.lockIllegal, live, target, Cpu.halt]
    exact ⟨rfl, memory⟩

omit placement in
private theorem ret_patch {s : Cpu} {m : Mem} {a : Val} {b : BitVec 8}
    (live : s.ms = none) (memory : ReadEq m (s.mem.write a b))
    (safe : PeerSafe (observed s ⟨.ret, 1⟩) a) :
    RelatedPatch (step ⟨.ret, 1⟩ s) (step ⟨.ret, 1⟩ {s with mem := m}) a b := by
  rw [return_mem_change s m live (read_peer memory _ (safe false _ _ List.mem_cons_self))]
  have same : (step ⟨.ret, 1⟩ s).mem = s.mem := by
    simp [step, Cpu.stopped, Op.lockIllegal, live, Cpu.readMem, Cpu.setReg, Regs.get, Cpu.halt]
    split <;> rfl
  refine ⟨rfl, ?_⟩
  change ReadEq m ((step ⟨.ret, 1⟩ s).mem.write a b)
  rwa [same]

private theorem caller_patch {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (live : s.ms = none) (i : Fin 34)
    (safe : PeerSafe (observed s instructions[i.val]!) a) :
    RelatedPatch (step instructions[i.val]! s) (step instructions[i.val]! t) a b := by
  let m := t.mem
  have clean : t = {s with mem := m} := related.1
  have memory : ReadEq m (s.mem.write a b) := related.2
  rw [clean]
  obtain ⟨i, bound⟩ := i
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact push_patch live memory .rbx 1 safe
  · exact push_patch live memory .rbp 1 safe
  · exact push_patch live memory .r12 2 safe
  · exact push_patch live memory .r13 2 safe
  · exact push_patch live memory .r14 2 safe
  · exact push_patch live memory .r15 2 safe
  · change RelatedPatch (step instructions[6]! s) (step instructions[6]! {s with mem := m}) a b
    simp [instructions, sites, setup, finish, step, Cpu.stopped, live, Op.lockIllegal,
      Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
      Cpu.setRipChecked, Cpu.halt, Cpu.undefBit, Cc.eval, wellFormed2, Operand.isMem]
    repeat split
    all_goals exact ⟨rfl, memory⟩
  · change RelatedPatch (step instructions[7]! s) (step instructions[7]! {s with mem := m}) a b
    simp [instructions, sites, setup, finish, step, Cpu.stopped, live, Op.lockIllegal,
      Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
      Cpu.setRipChecked, Cpu.halt, Cpu.undefBit, Cc.eval, wellFormed2, Operand.isMem]
    repeat split
    all_goals exact ⟨rfl, memory⟩
  · change RelatedPatch (step instructions[8]! s) (step instructions[8]! {s with mem := m}) a b
    simp [instructions, sites, setup, finish, step, Cpu.stopped, live, Op.lockIllegal,
      Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
      Cpu.setRipChecked, Cpu.halt, Cpu.undefBit, Cc.eval, wellFormed2, Operand.isMem]
    repeat split
    all_goals exact ⟨rfl, memory⟩
  · exact load_patch live memory .rdi .rbx 0 3 safe
  · exact store_patch live memory .rsp .rdi 32 5 safe
  · change RelatedPatch (step instructions[11]! s) (step instructions[11]! {s with mem := m}) a b
    simp [instructions, sites, setup, finish, step, Cpu.stopped, live, Op.lockIllegal,
      Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
      Cpu.setRipChecked, Cpu.halt, Cpu.undefBit, Cc.eval, wellFormed2, Operand.isMem]
    repeat split
    all_goals exact ⟨rfl, memory⟩
  · change RelatedPatch (step instructions[12]! s) (step instructions[12]! {s with mem := m}) a b
    simp [instructions, sites, setup, finish, step, Cpu.stopped, live, Op.lockIllegal,
      Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
      Cpu.setRipChecked, Cpu.halt, Cpu.undefBit, Cc.eval, wellFormed2, Operand.isMem]
    repeat split
    all_goals exact ⟨rfl, memory⟩
  · change RelatedPatch (step instructions[13]! s) (step instructions[13]! {s with mem := m}) a b
    simp [instructions, sites, setup, finish, step, Cpu.stopped, live, Op.lockIllegal,
      Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
      Cpu.setRipChecked, Cpu.halt, Cpu.undefBit, Cc.eval, wellFormed2, Operand.isMem]
    repeat split
    all_goals exact ⟨rfl, memory⟩
  · exact call_patch live memory callDelta safe
  · exact load_patch live memory .rax .rsp 40 5 safe
  · change RelatedPatch (step instructions[16]! s) (step instructions[16]! {s with mem := m}) a b
    simp [instructions, sites, setup, finish, step, Cpu.stopped, live, Op.lockIllegal,
      Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
      Cpu.setRipChecked, Cpu.halt, Cpu.undefBit, Cc.eval, wellFormed2, Operand.isMem]
    repeat split
    all_goals exact ⟨rfl, memory⟩
  · change RelatedPatch (step instructions[17]! s) (step instructions[17]! {s with mem := m}) a b
    simp [instructions, sites, setup, finish, step, Cpu.stopped, live, Op.lockIllegal,
      Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
      Cpu.setRipChecked, Cpu.halt, Cpu.undefBit, Cc.eval, wellFormed2, Operand.isMem]
    repeat split
    all_goals exact ⟨rfl, memory⟩
  · change RelatedPatch (step instructions[18]! s) (step instructions[18]! {s with mem := m}) a b
    simp [instructions, sites, setup, finish, step, Cpu.stopped, live, Op.lockIllegal,
      Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
      Cpu.setRipChecked, Cpu.halt, Cpu.undefBit, Cc.eval, wellFormed2, Operand.isMem]
    repeat split
    all_goals exact ⟨rfl, memory⟩
  · exact load_patch live memory .rcx .rax 360 7 safe
  · exact load_patch live memory .rdx .rbx 8 4 safe
  · change RelatedPatch (step instructions[21]! s) (step instructions[21]! {s with mem := m}) a b
    simp [instructions, sites, setup, finish, step, Cpu.stopped, live, Op.lockIllegal,
      Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
      Cpu.setRipChecked, Cpu.halt, Cpu.undefBit, Cc.eval, wellFormed2, Operand.isMem]
    repeat split
    all_goals exact ⟨rfl, memory⟩
  · change RelatedPatch (step instructions[22]! s) (step instructions[22]! {s with mem := m}) a b
    simp [instructions, sites, setup, finish, step, Cpu.stopped, live, Op.lockIllegal,
      Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
      Cpu.setRipChecked, Cpu.halt, Cpu.undefBit, Cc.eval, wellFormed2, Operand.isMem]
    repeat split
    all_goals exact ⟨rfl, memory⟩
  · change RelatedPatch (step instructions[23]! s) (step instructions[23]! {s with mem := m}) a b
    simp [instructions, sites, setup, finish, step, Cpu.stopped, live, Op.lockIllegal,
      Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
      Cpu.setRipChecked, Cpu.halt, Cpu.undefBit, Cc.eval, wellFormed2, Operand.isMem]
    repeat split
    all_goals exact ⟨rfl, memory⟩
  · exact store_patch live memory .rax .rcx 360 7 safe
  · change RelatedPatch (step instructions[25]! s) (step instructions[25]! {s with mem := m}) a b
    simp [instructions, sites, setup, finish, step, Cpu.stopped, live, Op.lockIllegal,
      Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
      Cpu.setRipChecked, Cpu.halt, Cpu.undefBit, Cc.eval, wellFormed2, Operand.isMem]
    repeat split
    all_goals exact ⟨rfl, memory⟩
  · change RelatedPatch (step instructions[26]! s) (step instructions[26]! {s with mem := m}) a b
    simp [instructions, sites, setup, finish, step, Cpu.stopped, live, Op.lockIllegal,
      Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
      Cpu.setRipChecked, Cpu.halt, Cpu.undefBit, Cc.eval, wellFormed2, Operand.isMem]
    repeat split
    all_goals exact ⟨rfl, memory⟩
  · exact pop_patch live memory .r15 2 (by decide) safe
  · exact pop_patch live memory .r14 2 (by decide) safe
  · exact pop_patch live memory .r13 2 (by decide) safe
  · exact pop_patch live memory .r12 2 (by decide) safe
  · exact pop_patch live memory .rbp 1 (by decide) safe
  · exact pop_patch live memory .rbx 1 (by decide) safe
  · exact ret_patch live memory safe


omit placement in
private theorem observed_mem (s : Cpu) (m : Mem) (inst : Instr) :
    observed {s with mem := m} inst = observed s inst := by
  cases inst with
  | mk op width => cases op <;> rfl

private theorem fetch_patch {base : Val} {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (away : ¬ Span base image.length a) :
    fetch base t = fetch base s := by
  have pc := congrArg Cpu.rip related.1
  have bytes : memoryImage base t.mem = memoryImage base s.mem := by
    unfold memoryImage
    apply List.map_congr_left
    intro i hi
    rw [related.2, Mem.read_write_ne _ _ _ _ (fun eq => away ⟨i, List.mem_range.mp hi, eq.symm⟩)]
  unfold fetch
  rw [pc, bytes]

theorem step_patch {base : Val} {s after patched : Cpu} {event : Event} {a : Val} {b : BitVec 8}
    (current : Step base s after event) (related : RelatedPatch s patched a b)
    (code : CodeSafe base a) (data : PeerSafe event a) :
    ∃ next, Step base patched next event ∧ RelatedPatch after next a b := by
  cases current with
  | caller i live pc fetched =>
    have running' : patched.ms = none := (congrArg Cpu.ms related.1).trans live
    have pc' : patched.rip = site base i := (congrArg Cpu.rip related.1).trans pc
    have found := (fetch_patch related code.1).trans fetched
    have same : observed patched instructions[i.val]! = observed s instructions[i.val]! := by
      rw [related.1, observed_mem]
    refine ⟨_, ?_, caller_patch related live i data⟩
    rw [← same]
    exact .caller i running' pc' found
  | callee mapped step =>
    obtain ⟨next, executed, relation⟩ := lookup_replay step related
      (fun i bound eq => code.2 ⟨i, bound, eq.symm⟩)
      (fun w p n seen i bound eq => data w p n seen ⟨i, bound, eq.symm⟩)
    exact ⟨next, .callee mapped executed, relation⟩

end Libp2p.QAcked.X86_64
