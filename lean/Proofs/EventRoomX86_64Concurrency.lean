import Proofs.EventRoomX86_64Steps
import Proofs.VarintLengthX86_64Concurrency

namespace Libp2p.EventRoom.X86_64
open X86
open Libp2p.ShellSize.X86_64 (zero_reg32 conditional_branch)
open Libp2p.VarintLength.X86_64 (ReadEq RelatedPatch StateEq applyStateWrites may_readN
  writeN_commute readEq_patch return_mem_change applyStateWrites_append)

private theorem read_peer {s : Cpu} {m : Mem} {a : Val} {b : BitVec 8}
    (memory : ReadEq m (s.mem.write a b)) (size : Size) (address : Val)
    (apart : ∀ i < size.bytes, address + BitVec.ofNat 64 i ≠ a) :
    m.readSize size address = s.mem.readSize size address := by
  apply may_readN
  intro i inside
  rw [memory, Mem.read_write_ne _ _ _ _ (apart i inside)]

private theorem store_peer {s : Cpu} {m : Mem} {a : Val} {b : BitVec 8}
    (memory : ReadEq m (s.mem.write a b)) (running : s.ms = none)
    (apart : ∀ i < 8, s.regs.get .rdx + BitVec.ofNat 64 i ≠ a) :
    RelatedPatch (step ⟨.mov .q (.mem {base := some .rdx}) (.reg .r8), 3⟩ s)
      (step ⟨.mov .q (.mem {base := some .rdx}) (.reg .r8), 3⟩ {s with mem := m}) a b := by
  rw [ShellSize.X86_64.mov_store s _ _ _ _ running,
    ShellSize.X86_64.mov_store {s with mem := m} _ _ _ _ running]
  exact ⟨rfl, writeN_commute memory _ _ _ (fun i hi => by
    change a ≠ s.regs.get .rdx + 0#64 + BitVec.ofNat 64 i
    rw [BitVec.add_zero]
    exact (apart i hi).symm)⟩

private theorem return_peer {s : Cpu} {m : Mem} {a : Val} {b : BitVec 8}
    (memory : ReadEq m (s.mem.write a b)) (running : s.ms = none)
    (apart : ∀ i < 8, s.regs.rsp + BitVec.ofNat 64 i ≠ a) :
    RelatedPatch (step ⟨.ret, 1⟩ s) (step ⟨.ret, 1⟩ {s with mem := m}) a b := by
  rw [return_mem_change s m running (read_peer memory .q _ apart)]
  have same : (step ⟨.ret, 1⟩ s).mem = s.mem := by
    simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.readMem, Cpu.setReg, Regs.get, Cpu.halt]
    split <;> rfl
  exact ⟨rfl, by change ReadEq m ((step ⟨.ret, 1⟩ s).mem.write a b); rw [same]; exact memory⟩

set_option maxHeartbeats 5000000 in
set_option linter.unusedSimpArgs false in
private theorem step_patch {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (running : s.ms = none)
    (index : Fin 37)
    (apart : ∀ write address n, (write, address, n) ∈ (observation s instructions[index.val]).2 →
      ∀ i < n, address + BitVec.ofNat 64 i ≠ a) :
    RelatedPatch (step instructions[index.val] s) (step instructions[index.val] t) a b := by
  let m := t.mem
  have clean : t = {s with mem := m} := related.1
  have memory : ReadEq m (s.mem.write a b) := related.2
  rw [clean]
  obtain ⟨i, bound⟩ := index
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [instruction_effect ⟨0, bound⟩ s running (fun _ bad => nomatch bad) (fun bad => nomatch bad),
      instruction_effect ⟨0, bound⟩ {s with mem := m} running (fun _ bad => nomatch bad) (fun bad => nomatch bad)]
    have agree := read_peer memory .q (s.regs.rsi + 8#64) (apart false _ 8 (by
      change (false, s.regs.rsi + 8#64, 8) ∈ [(false, s.regs.rsi + 0#64 + 8#64, 8)]
      simp only [BitVec.add_zero, List.mem_singleton]))
    simp only [effect] at ⊢
    change m.readSize .q (s.regs.rsi + 8) = _ at agree
    rw [agree]
    exact ⟨rfl, memory⟩
  · rw [instruction_effect ⟨1, bound⟩ s running (fun _ bad => nomatch bad) (fun bad => nomatch bad),
      instruction_effect ⟨1, bound⟩ {s with mem := m} running (fun _ bad => nomatch bad) (fun bad => nomatch bad)]
    exact ⟨rfl, memory⟩
  · change RelatedPatch (step ⟨.jcc .ne 40, 2⟩ s)
      (step ⟨.jcc .ne 40, 2⟩ {s with mem := m}) a b
    rw [conditional_branch s _ _ _ running, conditional_branch {s with mem := m} _ _ _ running]
    by_cases taken : Cc.eval .ne s.flags = true
    · simp only [if_pos taken]
      unfold Cpu.setRipChecked
      split <;> first | exact ⟨rfl, memory⟩ | simp only [Cpu.halt, running]; exact ⟨rfl, memory⟩
    · simp only [if_neg taken]
      exact ⟨rfl, memory⟩
  · rw [instruction_effect ⟨3, bound⟩ s running (fun _ bad => nomatch bad) (fun bad => nomatch bad),
      instruction_effect ⟨3, bound⟩ {s with mem := m} running (fun _ bad => nomatch bad) (fun bad => nomatch bad)]
    have agree := read_peer memory .q (s.regs.rdi + 1504#64) (apart false _ 8 (by
      change (false, s.regs.rdi + 1504#64, 8) ∈ [(false, s.regs.rdi + 0#64 + 1504#64, 8)]
      simp only [BitVec.add_zero, List.mem_singleton]))
    simp only [effect] at ⊢
    change m.readSize .q (s.regs.rdi + 1504) = _ at agree
    rw [agree]
    exact ⟨rfl, memory⟩
  · rw [instruction_effect ⟨4, bound⟩ s running (fun _ bad => nomatch bad) (fun bad => nomatch bad),
      instruction_effect ⟨4, bound⟩ {s with mem := m} running (fun _ bad => nomatch bad) (fun bad => nomatch bad)]
    exact ⟨rfl, memory⟩
  · rw [instruction_effect ⟨5, bound⟩ s running (fun _ bad => nomatch bad) (fun bad => nomatch bad),
      instruction_effect ⟨5, bound⟩ {s with mem := m} running (fun _ bad => nomatch bad) (fun bad => nomatch bad)]
    have agree := read_peer memory .q (s.regs.r9 + 0#64) (apart false _ 8 (by
      change (false, s.regs.r9 + 0#64, 8) ∈ [(false, s.regs.r9 + 0#64 + 0#64, 8)]
      simp only [BitVec.add_zero, List.mem_singleton]))
    simp only [effect] at ⊢
    change m.readSize .q (s.regs.r9 + 0) = _ at agree
    rw [agree]
    exact ⟨rfl, memory⟩
  · rw [instruction_effect ⟨6, bound⟩ s running (fun _ bad => nomatch bad) (fun bad => nomatch bad),
      instruction_effect ⟨6, bound⟩ {s with mem := m} running (fun _ bad => nomatch bad) (fun bad => nomatch bad)]
    exact ⟨rfl, memory⟩
  · rw [instruction_effect ⟨7, bound⟩ s running (fun _ bad => nomatch bad) (fun bad => nomatch bad),
      instruction_effect ⟨7, bound⟩ {s with mem := m} running (fun _ bad => nomatch bad) (fun bad => nomatch bad)]
    have agree := read_peer memory .q (s.regs.r9 + 16#64) (apart false _ 8 (by
      change (false, s.regs.r9 + 16#64, 8) ∈ [(false, s.regs.r9 + 0#64 + 16#64, 8)]
      simp only [BitVec.add_zero, List.mem_singleton]))
    simp only [effect] at ⊢
    change m.readSize .q (s.regs.r9 + 16) = _ at agree
    rw [agree]
    exact ⟨rfl, memory⟩
  · rw [instruction_effect ⟨8, bound⟩ s running (fun _ bad => nomatch bad) (fun bad => nomatch bad),
      instruction_effect ⟨8, bound⟩ {s with mem := m} running (fun _ bad => nomatch bad) (fun bad => nomatch bad)]
    exact ⟨rfl, memory⟩
  · rw [instruction_effect ⟨9, bound⟩ s running (fun _ bad => nomatch bad) (fun bad => nomatch bad),
      instruction_effect ⟨9, bound⟩ {s with mem := m} running (fun _ bad => nomatch bad) (fun bad => nomatch bad)]
    exact ⟨rfl, memory⟩
  · rw [instruction_effect ⟨10, bound⟩ s running (fun _ bad => nomatch bad) (fun bad => nomatch bad),
      instruction_effect ⟨10, bound⟩ {s with mem := m} running (fun _ bad => nomatch bad) (fun bad => nomatch bad)]
    have agree := read_peer memory .q (s.regs.rsi + 0#64) (apart false _ 8 (by
      change (false, s.regs.rsi + 0#64, 8) ∈ [(false, s.regs.rsi + 0#64 + 0#64, 8)]
      simp only [BitVec.add_zero, List.mem_singleton]))
    simp only [effect] at ⊢
    change m.readSize .q (s.regs.rsi + 0) = _ at agree
    rw [agree]
    exact ⟨rfl, memory⟩
  · rw [instruction_effect ⟨11, bound⟩ s running (fun _ bad => nomatch bad) (fun bad => nomatch bad),
      instruction_effect ⟨11, bound⟩ {s with mem := m} running (fun _ bad => nomatch bad) (fun bad => nomatch bad)]
    exact ⟨rfl, memory⟩
  · change RelatedPatch (step ⟨.jmp (.rel 78), 2⟩ s)
      (step ⟨.jmp (.rel 78), 2⟩ {s with mem := m}) a b
    simp [step, Cpu.stopped, running, Op.lockIllegal, Cpu.setRipChecked, Cpu.setRip]
    split <;> first | exact ⟨rfl, memory⟩ | simp only [Cpu.halt, running]; exact ⟨rfl, memory⟩
  · rw [instruction_effect ⟨13, bound⟩ s running (fun _ bad => nomatch bad) (fun bad => nomatch bad),
      instruction_effect ⟨13, bound⟩ {s with mem := m} running (fun _ bad => nomatch bad) (fun bad => nomatch bad)]
    exact ⟨rfl, memory⟩
  · change RelatedPatch (step ⟨.jcc .ne 14, 2⟩ s)
      (step ⟨.jcc .ne 14, 2⟩ {s with mem := m}) a b
    rw [conditional_branch s _ _ _ running, conditional_branch {s with mem := m} _ _ _ running]
    by_cases taken : Cc.eval .ne s.flags = true
    · simp only [if_pos taken]
      unfold Cpu.setRipChecked
      split <;> first | exact ⟨rfl, memory⟩ | simp only [Cpu.halt, running]; exact ⟨rfl, memory⟩
    · simp only [if_neg taken]
      exact ⟨rfl, memory⟩
  · rw [instruction_effect ⟨15, bound⟩ s running (fun _ bad => nomatch bad) (fun bad => nomatch bad),
      instruction_effect ⟨15, bound⟩ {s with mem := m} running (fun _ bad => nomatch bad) (fun bad => nomatch bad)]
    have agree := read_peer memory .q (s.regs.rsi + 24#64) (apart false _ 8 (by
      change (false, s.regs.rsi + 24#64, 8) ∈ [(false, s.regs.rsi + 0#64 + 24#64, 8)]
      simp only [BitVec.add_zero, List.mem_singleton]))
    simp only [effect] at ⊢
    change m.readSize .q (s.regs.rsi + 24) = _ at agree
    rw [agree]
    exact ⟨rfl, memory⟩
  · rw [instruction_effect ⟨16, bound⟩ s running (fun _ bad => nomatch bad) (fun bad => nomatch bad),
      instruction_effect ⟨16, bound⟩ {s with mem := m} running (fun _ bad => nomatch bad) (fun bad => nomatch bad)]
    exact ⟨rfl, memory⟩
  · rw [instruction_effect ⟨17, bound⟩ s running (fun _ bad => nomatch bad) (fun bad => nomatch bad),
      instruction_effect ⟨17, bound⟩ {s with mem := m} running (fun _ bad => nomatch bad) (fun bad => nomatch bad)]
    exact ⟨rfl, memory⟩
  · change RelatedPatch (step ⟨.jmp (.rel 58), 2⟩ s)
      (step ⟨.jmp (.rel 58), 2⟩ {s with mem := m}) a b
    simp [step, Cpu.stopped, running, Op.lockIllegal, Cpu.setRipChecked, Cpu.setRip]
    split <;> first | exact ⟨rfl, memory⟩ | simp only [Cpu.halt, running]; exact ⟨rfl, memory⟩
  · rw [instruction_effect ⟨19, bound⟩ s running (fun _ bad => nomatch bad) (fun bad => nomatch bad),
      instruction_effect ⟨19, bound⟩ {s with mem := m} running (fun _ bad => nomatch bad) (fun bad => nomatch bad)]
    exact ⟨rfl, memory⟩
  · change RelatedPatch (step ⟨.jcc .ne 20, 2⟩ s)
      (step ⟨.jcc .ne 20, 2⟩ {s with mem := m}) a b
    rw [conditional_branch s _ _ _ running, conditional_branch {s with mem := m} _ _ _ running]
    by_cases taken : Cc.eval .ne s.flags = true
    · simp only [if_pos taken]
      unfold Cpu.setRipChecked
      split <;> first | exact ⟨rfl, memory⟩ | simp only [Cpu.halt, running]; exact ⟨rfl, memory⟩
    · simp only [if_neg taken]
      exact ⟨rfl, memory⟩
  · rw [instruction_effect ⟨21, bound⟩ s running (fun _ bad => nomatch bad) (fun bad => nomatch bad),
      instruction_effect ⟨21, bound⟩ {s with mem := m} running (fun _ bad => nomatch bad) (fun bad => nomatch bad)]
    have agree := read_peer memory .q (s.regs.rdi + 1336#64) (apart false _ 8 (by
      change (false, s.regs.rdi + 1336#64, 8) ∈ [(false, s.regs.rdi + 0#64 + 1336#64, 8)]
      simp only [BitVec.add_zero, List.mem_singleton]))
    simp only [effect] at ⊢
    change m.readSize .q (s.regs.rdi + 1336) = _ at agree
    rw [agree]
    exact ⟨rfl, memory⟩
  · rw [instruction_effect ⟨22, bound⟩ s running (fun _ bad => nomatch bad) (fun bad => nomatch bad),
      instruction_effect ⟨22, bound⟩ {s with mem := m} running (fun _ bad => nomatch bad) (fun bad => nomatch bad)]
    exact ⟨rfl, memory⟩
  · rw [instruction_effect ⟨23, bound⟩ s running (fun _ bad => nomatch bad) (fun bad => nomatch bad),
      instruction_effect ⟨23, bound⟩ {s with mem := m} running (fun _ bad => nomatch bad) (fun bad => nomatch bad)]
    exact ⟨rfl, memory⟩
  · change RelatedPatch (step ⟨.jmp (.rel 32), 2⟩ s)
      (step ⟨.jmp (.rel 32), 2⟩ {s with mem := m}) a b
    simp [step, Cpu.stopped, running, Op.lockIllegal, Cpu.setRipChecked, Cpu.setRip]
    split <;> first | exact ⟨rfl, memory⟩ | simp only [Cpu.halt, running]; exact ⟨rfl, memory⟩
  · rw [instruction_effect ⟨25, bound⟩ s running (fun _ bad => nomatch bad) (fun bad => nomatch bad),
      instruction_effect ⟨25, bound⟩ {s with mem := m} running (fun _ bad => nomatch bad) (fun bad => nomatch bad)]
    exact ⟨rfl, memory⟩
  · change RelatedPatch (step ⟨.jcc .e 20, 2⟩ s)
      (step ⟨.jcc .e 20, 2⟩ {s with mem := m}) a b
    rw [conditional_branch s _ _ _ running, conditional_branch {s with mem := m} _ _ _ running]
    by_cases taken : Cc.eval .e s.flags = true
    · simp only [if_pos taken]
      unfold Cpu.setRipChecked
      split <;> first | exact ⟨rfl, memory⟩ | simp only [Cpu.halt, running]; exact ⟨rfl, memory⟩
    · simp only [if_neg taken]
      exact ⟨rfl, memory⟩
  · rw [instruction_effect ⟨27, bound⟩ s running (fun _ bad => nomatch bad) (fun bad => nomatch bad),
      instruction_effect ⟨27, bound⟩ {s with mem := m} running (fun _ bad => nomatch bad) (fun bad => nomatch bad)]
    exact ⟨rfl, memory⟩
  · change RelatedPatch (step ⟨.jcc .e 14, 2⟩ s)
      (step ⟨.jcc .e 14, 2⟩ {s with mem := m}) a b
    rw [conditional_branch s _ _ _ running, conditional_branch {s with mem := m} _ _ _ running]
    by_cases taken : Cc.eval .e s.flags = true
    · simp only [if_pos taken]
      unfold Cpu.setRipChecked
      split <;> first | exact ⟨rfl, memory⟩ | simp only [Cpu.halt, running]; exact ⟨rfl, memory⟩
    · simp only [if_neg taken]
      exact ⟨rfl, memory⟩
  · rw [instruction_effect ⟨29, bound⟩ s running (fun _ bad => nomatch bad) (fun bad => nomatch bad),
      instruction_effect ⟨29, bound⟩ {s with mem := m} running (fun _ bad => nomatch bad) (fun bad => nomatch bad)]
    exact ⟨rfl, memory⟩
  · change RelatedPatch (step ⟨.jcc .e 8, 2⟩ s)
      (step ⟨.jcc .e 8, 2⟩ {s with mem := m}) a b
    rw [conditional_branch s _ _ _ running, conditional_branch {s with mem := m} _ _ _ running]
    by_cases taken : Cc.eval .e s.flags = true
    · simp only [if_pos taken]
      unfold Cpu.setRipChecked
      split <;> first | exact ⟨rfl, memory⟩ | simp only [Cpu.halt, running]; exact ⟨rfl, memory⟩
    · simp only [if_neg taken]
      exact ⟨rfl, memory⟩
  · rw [instruction_effect ⟨31, bound⟩ s running (fun _ bad => nomatch bad) (fun bad => nomatch bad),
      instruction_effect ⟨31, bound⟩ {s with mem := m} running (fun _ bad => nomatch bad) (fun bad => nomatch bad)]
    exact ⟨rfl, memory⟩
  · change RelatedPatch (step ⟨.jmp (.rel 6), 2⟩ s)
      (step ⟨.jmp (.rel 6), 2⟩ {s with mem := m}) a b
    simp [step, Cpu.stopped, running, Op.lockIllegal, Cpu.setRipChecked, Cpu.setRip]
    split <;> first | exact ⟨rfl, memory⟩ | simp only [Cpu.halt, running]; exact ⟨rfl, memory⟩
  · rw [instruction_effect ⟨33, bound⟩ s running (fun _ bad => nomatch bad) (fun bad => nomatch bad),
      instruction_effect ⟨33, bound⟩ {s with mem := m} running (fun _ bad => nomatch bad) (fun bad => nomatch bad)]
    exact ⟨rfl, memory⟩
  · apply store_peer memory running
    exact apart true _ 8 (by
      change (true, s.regs.rdx, 8) ∈ [(true, s.regs.rdx + 0#64 + 0#64, 8)]
      simp only [BitVec.add_zero, List.mem_singleton])
  · rw [instruction_effect ⟨35, bound⟩ s running (fun _ bad => nomatch bad) (fun bad => nomatch bad),
      instruction_effect ⟨35, bound⟩ {s with mem := m} running (fun _ bad => nomatch bad) (fun bad => nomatch bad)]
    exact ⟨rfl, memory⟩
  · exact return_peer memory running (apart false _ 8 List.mem_cons_self)

private theorem fetch_peer {base : Val} {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b)
    (outside : ∀ i < image.length, base + BitVec.ofNat 64 i ≠ a) :
    fetch base t = fetch base s := by
  have pc := congrArg Cpu.rip related.1
  have bytes : memoryImage base t.mem = memoryImage base s.mem := by
    unfold memoryImage
    apply List.map_congr_left
    intro i member
    rw [related.2, Mem.read_write_ne _ _ _ _ (outside i (List.mem_range.mp member))]
  unfold fetch
  rw [pc, bytes]

private theorem observation_mem (s : Cpu) (m : Mem) (inst : Instr) :
    observation {s with mem := m} inst = observation s inst := by
  cases inst with
  | mk op width => cases op <;> rfl

private theorem step_replay {base : Val} {s after patched : Cpu} {event : Event} {a : Val} {b : BitVec 8}
    (current : ObservedStep base s after event) (related : RelatedPatch s patched a b)
    (code : ∀ i < image.length, base + BitVec.ofNat 64 i ≠ a)
    (data : ∀ write address n, (write, address, n) ∈ event.2 →
      ∀ i < n, address + BitVec.ofNat 64 i ≠ a) :
    ∃ next, ObservedStep base patched next event ∧ RelatedPatch after next a b := by
  cases current with
  | exec site running fetched =>
    have running' : patched.ms = none := (congrArg Cpu.ms related.1).trans running
    have fetched' := (fetch_peer related code).trans fetched
    have observed : observation patched instructions[site.val] = observation s instructions[site.val] := by
      rw [related.1, observation_mem]
    refine ⟨step instructions[site.val] patched, ?_,
      step_patch related running ⟨site.val, site.isLt⟩ data⟩
    rw [← observed]
    exact .exec site running' fetched'

private theorem retires_patch {base : Val} {s t : Cpu} {events : List Event}
    (run : Retires base events s t) (a : Val) (b : BitVec 8)
    (code : ∀ i < image.length, base + BitVec.ofNat 64 i ≠ a)
    (data : ∀ event ∈ events, ∀ write address n, (write, address, n) ∈ event.2 →
      ∀ i < n, address + BitVec.ofNat 64 i ≠ a)
    (patched : Cpu) (related : RelatedPatch s patched a b) :
    ∃ final, Retires base events patched final ∧ RelatedPatch t final a b := by
  induction run generalizing patched with
  | done => exact ⟨patched, .done _, related⟩
  | next current tail ih =>
    obtain ⟨after, stepped, nextRelation⟩ := step_replay current related code
      (data _ List.mem_cons_self)
    obtain ⟨final, trace, finalRelation⟩ := ih
      (fun event member => data event (List.mem_cons_of_mem _ member)) after nextRelation
    exact ⟨final, .next stepped trace, finalRelation⟩

private theorem retires_patches {base : Val} {s t : Cpu} {events : List Event}
    (run : Retires base events s t) (writes : List (Val × BitVec 8))
    (code : ∀ w ∈ writes, ∀ i < image.length, base + BitVec.ofNat 64 i ≠ w.1)
    (data : ∀ w ∈ writes, ∀ event ∈ events, ∀ write address n, (write, address, n) ∈ event.2 →
      ∀ i < n, address + BitVec.ofNat 64 i ≠ w.1) :
    ∃ final, Retires base events (applyStateWrites s writes) final ∧
      StateEq (applyStateWrites t writes) final := by
  induction writes generalizing s t with
  | nil => exact ⟨t, run, VarintLength.X86_64.StateEq.refl t⟩
  | cons w rest ih =>
    obtain ⟨middle, replay, relation⟩ := retires_patch run w.1 w.2 (code w (by simp))
      (data w (by simp)) {s with mem := s.mem.write w.1 w.2} ⟨rfl, fun _ => rfl⟩
    obtain ⟨final, later, same⟩ := ih replay
      (fun z member => code z (List.mem_cons_of_mem _ member))
      (fun z member => data z (List.mem_cons_of_mem _ member))
    have middleEq : StateEq {t with mem := t.mem.write w.1 w.2} middle := relation
    exact ⟨final, later, VarintLength.X86_64.StateEq.trans
      (VarintLength.X86_64.StateEq.writes middleEq rest) same⟩

private theorem peers_before {base : Val} {s t : Cpu} {events : List Event} (writes : List (Val × BitVec 8))
    (run : Interleaves base events (applyStateWrites s writes) t) : Interleaves base events s t := by
  induction writes generalizing s with
  | nil => exact run
  | cons w rest ih => exact .peer w.1 w.2 (ih run)

/-- Realize every finite selection of peer stores between fetched instructions. -/
theorem retires_schedule {base : Val} {s t : Cpu} {events : List Event}
    (run : Retires base events s t)
    (slots : List (List (Val × BitVec 8))) (size : slots.length = events.length + 1)
    (code : ∀ w ∈ slots.flatten, ∀ i < image.length, base + BitVec.ofNat 64 i ≠ w.1)
    (data : ∀ w ∈ slots.flatten, ∀ event ∈ events, ∀ write address n, (write, address, n) ∈ event.2 →
      ∀ i < n, address + BitVec.ofNat 64 i ≠ w.1) :
    ∃ final, Interleaves base events s final ∧ StateEq (applyStateWrites t slots.flatten) final := by
  induction events generalizing s t slots with
  | nil =>
    cases run with
    | done state =>
      cases slots with
      | nil => simp at size
      | cons first tail =>
        have tailNil : tail = [] := by
          cases tail with
          | nil => rfl
          | cons x xs => simp at size
        subst tail
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
        exact ⟨applyStateWrites _ first, peers_before first (.done _),
          VarintLength.X86_64.StateEq.refl _⟩
  | cons event rest ih =>
    cases slots with
    | nil => simp at size
    | cons first later =>
      have laterSize : later.length = rest.length + 1 := by simpa using size
      have firstCode : ∀ w ∈ first, ∀ i < image.length, base + BitVec.ofNat 64 i ≠ w.1 := by
        intro w member; apply code w; simp [member]
      have firstData : ∀ w ∈ first, ∀ e ∈ event :: rest, ∀ write address n,
          (write, address, n) ∈ e.2 → ∀ i < n, address + BitVec.ofNat 64 i ≠ w.1 := by
        intro w member; apply data w; simp [member]
      have laterCode : ∀ w ∈ later.flatten, ∀ i < image.length, base + BitVec.ofNat 64 i ≠ w.1 := by
        intro w member; apply code w; simp [member]
      have laterData : ∀ w ∈ later.flatten, ∀ e ∈ rest, ∀ write address n,
          (write, address, n) ∈ e.2 → ∀ i < n, address + BitVec.ofNat 64 i ≠ w.1 := by
        intro w member e eMember; apply data w <;> simp [member, eMember]
      obtain ⟨middle, replay, middleEq⟩ := retires_patches run first firstCode firstData
      cases replay with
      | next firstStep restSteps =>
        obtain ⟨final, scheduled, scheduledEq⟩ := ih restSteps later laterSize laterCode laterData
        have all := peers_before first (Interleaves.cpu firstStep scheduled)
        have combined := VarintLength.X86_64.StateEq.trans
          (VarintLength.X86_64.StateEq.writes middleEq later.flatten) scheduledEq
        exact ⟨final, all, by simpa [List.flatten_cons, applyStateWrites_append] using combined⟩

end Libp2p.EventRoom.X86_64
