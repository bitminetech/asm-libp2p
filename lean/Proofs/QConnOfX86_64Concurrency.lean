import Proofs.QConnOfX86_64Steps
import Proofs.VarintLengthX86_64Concurrency

namespace Libp2p.QConnOf.X86_64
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


private theorem plain_effect (s : Cpu) (i : Fin 23) (running : s.ms = none)
    (regular : i.val ≠ 22) : step instructions[i.val] s = effect i s :=
  instruction_effect i s running (fun last => False.elim (regular last))

set_option maxHeartbeats 10000000 in
set_option linter.unusedSimpArgs false in
private theorem step_patch {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (running : s.ms = none)
    (i : Fin 23)
    (apart : ∀ write address n, (write, address, n) ∈ (observation s instructions[i.val]).2 →
      ∀ j < n, address + BitVec.ofNat 64 j ≠ a) :
    RelatedPatch (step instructions[i.val] s) (step instructions[i.val] t) a b := by
  let m := t.mem
  have clean : t = {s with mem := m} := related.1
  have memory : ReadEq m (s.mem.write a b) := related.2
  rw [clean]
  obtain ⟨i, bound⟩ := i
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change RelatedPatch (step instructions[(0 : Fin 23).val] s)
      (step instructions[(0 : Fin 23).val] {s with mem := m}) a b
    erw [plain_effect s 0 running (by decide), plain_effect {s with mem := m} 0 running (by decide)]
    have eq := read_peer memory .q (s.regs.rsi)
      (apart false (s.regs.rsi) 8 (by simp [observation, instructions, sites, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, Scale.toVal, mapOperand]))
    constructor
    · simp only [effect, Cpu.setRip, Cpu.setReg, Cpu.setFlags]
      erw [eq] <;> rfl
    · exact memory
  · change RelatedPatch (step instructions[(1 : Fin 23).val] s)
      (step instructions[(1 : Fin 23).val] {s with mem := m}) a b
    erw [plain_effect s 1 running (by decide), plain_effect {s with mem := m} 1 running (by decide)]
    exact ⟨rfl, memory⟩
  · change RelatedPatch (step instructions[(2 : Fin 23).val] s)
      (step instructions[(2 : Fin 23).val] {s with mem := m}) a b
    erw [plain_effect s 2 running (by decide), plain_effect {s with mem := m} 2 running (by decide)]
    have eq := read_peer memory .q (s.regs.rdi + 1304#64)
      (apart false (s.regs.rdi + 1304#64) 8 (by simp [observation, instructions, sites, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, Scale.toVal, mapOperand]))
    constructor
    · simp only [effect, Cpu.setRip, Cpu.setReg, Cpu.setFlags]
      erw [eq] <;> rfl
    · exact memory
  · change RelatedPatch (step instructions[(3 : Fin 23).val] s)
      (step instructions[(3 : Fin 23).val] {s with mem := m}) a b
    erw [plain_effect s 3 running (by decide), plain_effect {s with mem := m} 3 running (by decide)]
    exact ⟨rfl, memory⟩
  · change RelatedPatch (step instructions[(4 : Fin 23).val] s)
      (step instructions[(4 : Fin 23).val] {s with mem := m}) a b
    erw [plain_effect s 4 running (by decide), plain_effect {s with mem := m} 4 running (by decide)]
    change RelatedPatch (if Cc.eval .ae s.flags then _ else _)
      (if Cc.eval .ae s.flags then _ else _) a b
    cases flag : Cc.eval .ae s.flags <;>
      simp only [flag, Bool.false_eq_true, if_false, if_true]
    · exact ⟨rfl, memory⟩
    · cases ok : canonical (s.rip + 2 + 63) <;>
        simp only [Cpu.setRipChecked, Cpu.halt, running, ok, Bool.false_eq_true, if_false, if_true] <;>
        exact ⟨rfl, memory⟩
  · change RelatedPatch (step instructions[(5 : Fin 23).val] s)
      (step instructions[(5 : Fin 23).val] {s with mem := m}) a b
    erw [plain_effect s 5 running (by decide), plain_effect {s with mem := m} 5 running (by decide)]
    have eq := read_peer memory .q (s.regs.rdi + 1496#64)
      (apart false (s.regs.rdi + 1496#64) 8 (by simp [observation, instructions, sites, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, Scale.toVal, mapOperand]))
    constructor
    · simp only [effect, Cpu.setRip, Cpu.setReg, Cpu.setFlags]
      erw [eq] <;> rfl
    · exact memory
  · change RelatedPatch (step instructions[(6 : Fin 23).val] s)
      (step instructions[(6 : Fin 23).val] {s with mem := m}) a b
    erw [plain_effect s 6 running (by decide), plain_effect {s with mem := m} 6 running (by decide)]
    exact ⟨rfl, memory⟩
  · change RelatedPatch (step instructions[(7 : Fin 23).val] s)
      (step instructions[(7 : Fin 23).val] {s with mem := m}) a b
    erw [plain_effect s 7 running (by decide), plain_effect {s with mem := m} 7 running (by decide)]
    have eq := read_peer memory .d (mapOperand s)
      (apart false (mapOperand s) 4 (by simp [observation, instructions, sites, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, Scale.toVal, mapOperand]))
    constructor
    · simp only [effect, Cpu.setRip, Cpu.setReg, Cpu.setFlags]
      erw [eq] <;> rfl
    · exact memory
  · change RelatedPatch (step instructions[(8 : Fin 23).val] s)
      (step instructions[(8 : Fin 23).val] {s with mem := m}) a b
    erw [plain_effect s 8 running (by decide), plain_effect {s with mem := m} 8 running (by decide)]
    exact ⟨rfl, memory⟩
  · change RelatedPatch (step instructions[(9 : Fin 23).val] s)
      (step instructions[(9 : Fin 23).val] {s with mem := m}) a b
    erw [plain_effect s 9 running (by decide), plain_effect {s with mem := m} 9 running (by decide)]
    change RelatedPatch (if Cc.eval .ae s.flags then _ else _)
      (if Cc.eval .ae s.flags then _ else _) a b
    cases flag : Cc.eval .ae s.flags <;>
      simp only [flag, Bool.false_eq_true, if_false, if_true]
    · exact ⟨rfl, memory⟩
    · cases ok : canonical (s.rip + 2 + 44) <;>
        simp only [Cpu.setRipChecked, Cpu.halt, running, ok, Bool.false_eq_true, if_false, if_true] <;>
        exact ⟨rfl, memory⟩
  · change RelatedPatch (step instructions[(10 : Fin 23).val] s)
      (step instructions[(10 : Fin 23).val] {s with mem := m}) a b
    erw [plain_effect s 10 running (by decide), plain_effect {s with mem := m} 10 running (by decide)]
    exact ⟨rfl, memory⟩
  · change RelatedPatch (step instructions[(11 : Fin 23).val] s)
      (step instructions[(11 : Fin 23).val] {s with mem := m}) a b
    erw [plain_effect s 11 running (by decide), plain_effect {s with mem := m} 11 running (by decide)]
    have eq := read_peer memory .q (s.regs.rdi + 1296#64)
      (apart false (s.regs.rdi + 1296#64) 8 (by simp [observation, instructions, sites, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, Scale.toVal, mapOperand]))
    constructor
    · simp only [effect, Cpu.setRip, Cpu.setReg, Cpu.setFlags]
      erw [eq] <;> rfl
    · exact memory
  · change RelatedPatch (step instructions[(12 : Fin 23).val] s)
      (step instructions[(12 : Fin 23).val] {s with mem := m}) a b
    erw [plain_effect s 12 running (by decide), plain_effect {s with mem := m} 12 running (by decide)]
    exact ⟨rfl, memory⟩
  · change RelatedPatch (step instructions[(13 : Fin 23).val] s)
      (step instructions[(13 : Fin 23).val] {s with mem := m}) a b
    erw [plain_effect s 13 running (by decide), plain_effect {s with mem := m} 13 running (by decide)]
    have eq := read_peer memory .d (s.regs.r10 + 4#64)
      (apart false (s.regs.r10 + 4#64) 4 (by simp [observation, instructions, sites, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, Scale.toVal, mapOperand]))
    constructor
    · simp only [effect, Cpu.setRip, Cpu.setReg, Cpu.setFlags]
      erw [eq] <;> rfl
    · exact memory
  · change RelatedPatch (step instructions[(14 : Fin 23).val] s)
      (step instructions[(14 : Fin 23).val] {s with mem := m}) a b
    erw [plain_effect s 14 running (by decide), plain_effect {s with mem := m} 14 running (by decide)]
    change RelatedPatch (if Cc.eval .e s.flags then _ else _)
      (if Cc.eval .e s.flags then _ else _) a b
    cases flag : Cc.eval .e s.flags <;>
      simp only [flag, Bool.false_eq_true, if_false, if_true]
    · exact ⟨rfl, memory⟩
    · cases ok : canonical (s.rip + 2 + 19) <;>
        simp only [Cpu.setRipChecked, Cpu.halt, running, ok, Bool.false_eq_true, if_false, if_true] <;>
        exact ⟨rfl, memory⟩
  · change RelatedPatch (step instructions[(15 : Fin 23).val] s)
      (step instructions[(15 : Fin 23).val] {s with mem := m}) a b
    erw [plain_effect s 15 running (by decide), plain_effect {s with mem := m} 15 running (by decide)]
    have eq := read_peer memory .q (s.regs.r10 + 8#64)
      (apart false (s.regs.r10 + 8#64) 8 (by simp [observation, instructions, sites, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, Scale.toVal, mapOperand]))
    constructor
    · simp only [effect, Cpu.setRip, Cpu.setReg, Cpu.setFlags]
      erw [eq] <;> rfl
    · exact memory
  · change RelatedPatch (step instructions[(16 : Fin 23).val] s)
      (step instructions[(16 : Fin 23).val] {s with mem := m}) a b
    erw [plain_effect s 16 running (by decide), plain_effect {s with mem := m} 16 running (by decide)]
    change RelatedPatch (if Cc.eval .e s.flags then _ else _)
      (if Cc.eval .e s.flags then _ else _) a b
    cases flag : Cc.eval .e s.flags <;>
      simp only [flag, Bool.false_eq_true, if_false, if_true]
    · exact ⟨rfl, memory⟩
    · cases ok : canonical (s.rip + 2 + 9) <;>
        simp only [Cpu.setRipChecked, Cpu.halt, running, ok, Bool.false_eq_true, if_false, if_true] <;>
        exact ⟨rfl, memory⟩
  · change RelatedPatch (step instructions[(17 : Fin 23).val] s)
      (step instructions[(17 : Fin 23).val] {s with mem := m}) a b
    erw [plain_effect s 17 running (by decide), plain_effect {s with mem := m} 17 running (by decide)]
    have eq := read_peer memory .q (s.regs.r10 + 1664#64)
      (apart false (s.regs.r10 + 1664#64) 8 (by simp [observation, instructions, sites, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, Scale.toVal, mapOperand]))
    constructor
    · simp only [effect, Cpu.setRip, Cpu.setReg, Cpu.setFlags]
      erw [eq] <;> rfl
    · exact memory
  · change RelatedPatch (step instructions[(18 : Fin 23).val] s)
      (step instructions[(18 : Fin 23).val] {s with mem := m}) a b
    erw [plain_effect s 18 running (by decide), plain_effect {s with mem := m} 18 running (by decide)]
    change RelatedPatch (if Cc.eval .e s.flags then _ else _)
      (if Cc.eval .e s.flags then _ else _) a b
    cases flag : Cc.eval .e s.flags <;>
      simp only [flag, Bool.false_eq_true, if_false, if_true]
    · exact ⟨rfl, memory⟩
    · cases ok : canonical (s.rip + 2 + 2) <;>
        simp only [Cpu.setRipChecked, Cpu.halt, running, ok, Bool.false_eq_true, if_false, if_true] <;>
        exact ⟨rfl, memory⟩
  · change RelatedPatch (step instructions[(19 : Fin 23).val] s)
      (step instructions[(19 : Fin 23).val] {s with mem := m}) a b
    erw [plain_effect s 19 running (by decide), plain_effect {s with mem := m} 19 running (by decide)]
    exact ⟨rfl, memory⟩
  · change RelatedPatch (step instructions[(20 : Fin 23).val] s)
      (step instructions[(20 : Fin 23).val] {s with mem := m}) a b
    erw [plain_effect s 20 running (by decide), plain_effect {s with mem := m} 20 running (by decide)]
    refine ⟨rfl, writeN_commute memory _ _ _ ?_⟩
    intro j inside
    exact (apart true s.regs.rdx 8 (by simp [observation, instructions, sites, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, Scale.toVal, mapOperand]) j inside).symm
  · change RelatedPatch (step instructions[(21 : Fin 23).val] s)
      (step instructions[(21 : Fin 23).val] {s with mem := m}) a b
    erw [plain_effect s 21 running (by decide), plain_effect {s with mem := m} 21 running (by decide)]
    exact ⟨rfl, memory⟩
  · exact return_peer memory running
      (apart false s.regs.rsp 8 (by change (_, _, _) ∈ [(_, _, _)]; exact List.mem_cons_self))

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
      step_patch related running site data⟩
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

end Libp2p.QConnOf.X86_64
