import Proofs.ShellPollSetX86_64
import Proofs.VarintLengthX86_64Concurrency

namespace Libp2p.ShellPollSet.X86_64
open X86
open Libp2p.ShellSize.X86_64 (zero_reg32)
open Libp2p.VarintLength.X86_64 (ReadEq RelatedPatch StateEq applyStateWrites may_readN
  writeN_commute readEq_patch return_mem_change applyStateWrites_append)

private theorem read_peer {s : Cpu} {m : Mem} {a : Val} {b : BitVec 8}
    (memory : ReadEq m (s.mem.write a b)) (size : Size) (address : Val)
    (apart : ∀ i < size.bytes, address + BitVec.ofNat 64 i ≠ a) :
    m.readSize size address = s.mem.readSize size address := by
  apply may_readN
  intro i inside
  rw [memory, Mem.read_write_ne _ _ _ _ (apart i inside)]


private theorem load_peer {s : Cpu} {m : Mem} {a : Val} {b : BitVec 8}
    (memory : ReadEq m (s.mem.write a b)) (running : s.ms = none)
    (dst src : GPR) (size : Size) (width : Nat)
    (apart : ∀ i < size.bytes, s.regs.get src + BitVec.ofNat 64 i ≠ a) :
    RelatedPatch (step ⟨.mov size (.reg dst) (.mem {base := some src}), width⟩ s)
      (step ⟨.mov size (.reg dst) (.mem {base := some src}), width⟩ {s with mem := m}) a b := by
  have value := read_peer memory size _ apart
  rw [movSized_load s dst src size width running, movSized_load {s with mem := m} dst src size width running]
  change RelatedPatch _ ((({s with mem := m} : Cpu).setReg size dst
    (m.readSize size (s.regs.get src))).setRip (s.rip + BitVec.ofNat 64 width)) a b
  rw [value]
  exact ⟨rfl, memory⟩

private theorem store_peer {s : Cpu} {m : Mem} {a : Val} {b : BitVec 8}
    (memory : ReadEq m (s.mem.write a b)) (running : s.ms = none)
    (src dst : GPR) (size : Size) (disp : Val) (width : Nat)
    (apart : ∀ i < size.bytes, s.regs.get dst + disp + BitVec.ofNat 64 i ≠ a) :
    RelatedPatch (step ⟨.mov size (.mem {base := some dst, disp}) (.reg src), width⟩ s)
      (step ⟨.mov size (.mem {base := some dst, disp}) (.reg src), width⟩ {s with mem := m}) a b := by
  rw [movSized_store s src dst size disp width running, movSized_store {s with mem := m} src dst size disp width running]
  exact ⟨rfl, writeN_commute memory _ _ _ (fun i hi => (apart i hi).symm)⟩

private theorem clear_peer {s : Cpu} {m : Mem} {a : Val} {b : BitVec 8}
    (memory : ReadEq m (s.mem.write a b)) (running : s.ms = none)
    (dst : GPR) (disp : Val) (width : Nat)
    (apart : ∀ i < 2, s.regs.get dst + disp + BitVec.ofNat 64 i ≠ a) :
    RelatedPatch (step ⟨.mov .w (.mem {base := some dst, disp}) (.imm 0), width⟩ s)
      (step ⟨.mov .w (.mem {base := some dst, disp}) (.imm 0), width⟩ {s with mem := m}) a b := by
  rw [mov_zero s dst disp width running, mov_zero {s with mem := m} dst disp width running]
  exact ⟨rfl, writeN_commute memory _ _ _ (fun i hi => (apart i hi).symm)⟩

private theorem events_peer {s : Cpu} {m : Mem} {a : Val} {b : BitVec 8}
    (memory : ReadEq m (s.mem.write a b)) (running : s.ms = none)
    (apart : ∀ i < 2, s.regs.rsi + BitVec.ofNat 64 i ≠ a) :
    RelatedPatch (step ⟨.movx .zero .d .w .rsi (.mem {base := some .rsi}), 3⟩ s)
      (step ⟨.movx .zero .d .w .rsi (.mem {base := some .rsi}), 3⟩ {s with mem := m}) a b := by
  have value := read_peer memory .w _ apart
  rw [mov_events s running, mov_events {s with mem := m} running]
  change RelatedPatch _ ((({s with mem := m} : Cpu).setReg .d .rsi
    (Value.zext .w (m.readSize .w s.regs.rsi))).setRip (s.rip + 3)) a b
  rw [value]
  exact ⟨rfl, memory⟩

private theorem return_peer {s : Cpu} {m : Mem} {a : Val} {b : BitVec 8}
    (memory : ReadEq m (s.mem.write a b)) (running : s.ms = none)
    (apart : ∀ i < 8, s.regs.rsp + BitVec.ofNat 64 i ≠ a) :
    RelatedPatch (step ⟨.ret, 1⟩ s) (step ⟨.ret, 1⟩ {s with mem := m}) a b := by
  rw [return_mem_change s m running (read_peer memory .q _ apart)]
  have same : (step ⟨.ret, 1⟩ s).mem = s.mem := by
    simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.readMem, Cpu.setReg, Regs.get, Cpu.halt]
    split <;> rfl
  exact ⟨rfl, by change ReadEq m ((step ⟨.ret, 1⟩ s).mem.write a b); rw [same]; exact memory⟩

set_option linter.unusedSimpArgs false in
private theorem step_patch {layout : Layout} {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (running : s.ms = none)
    (inst : Instr) (leaf : inst ∈ instructions layout)
    (apart : ∀ write address n, (write, address, n) ∈ (observation s inst).2 →
      ∀ i < n, address + BitVec.ofNat 64 i ≠ a) :
    RelatedPatch (step inst s) (step inst t) a b := by
  let m := t.mem
  have clean : t = {s with mem := m} := related.1
  have memory : ReadEq m (s.mem.write a b) := related.2
  rw [clean]
  cases layout <;> simp only [instructions, sites, loadIndex, tailSites, List.cons_append, List.nil_append,
    List.map_cons, List.map_nil, Prod.snd, List.mem_cons, List.not_mem_nil, or_false] at leaf
  · rcases leaf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact load_peer memory running _ _ .q _ (apart false _ 8 (by simp [observation,
        YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset]))
    · rw [lea_index s .rcx .rcx .rdx .s8 4 running, lea_index {s with mem := m} .rcx .rcx .rdx .s8 4 running]
      exact ⟨rfl, memory⟩
    · exact load_peer memory running _ _ .d _ (apart false _ 4 (by simp [observation,
        YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset]))
    · exact store_peer memory running _ _ .d _ _ (apart true _ 4 (by simp [observation,
        YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset]))
    · exact events_peer memory running (apart false _ 2 (by simp [observation,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get]))
    · exact store_peer memory running _ _ .w _ _ (apart true _ 2 (by simp [observation,
        YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset]))
    · exact clear_peer memory running _ _ _ (apart true _ 2 (by simp [observation,
        YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset]))
    · rw [zero_reg32 s .rax 2 running, zero_reg32 {s with mem := m} .rax 2 running]
      exact ⟨rfl, memory⟩
    · exact return_peer memory running (apart false _ 8 (by simp [observation,
        YamuxHeader.X86_64.candidateDataAccess]))
  · rcases leaf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact load_peer memory running _ _ .q _ (apart false _ 8 (by simp [observation,
        YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset]))
    · rw [shift_index s running, shift_index {s with mem := m} running]
      exact ⟨rfl, memory⟩
    · rw [lea_index s .rcx .rcx .rdx .s1 4 running, lea_index {s with mem := m} .rcx .rcx .rdx .s1 4 running]
      exact ⟨rfl, memory⟩
    · exact load_peer memory running _ _ .q _ (apart false _ 8 (by simp [observation,
        YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset]))
    · exact store_peer memory running _ _ .q _ _ (apart true _ 8 (by simp [observation,
        YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset]))
    · exact events_peer memory running (apart false _ 2 (by simp [observation,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get]))
    · exact store_peer memory running _ _ .w _ _ (apart true _ 2 (by simp [observation,
        YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset]))
    · exact clear_peer memory running _ _ _ (apart true _ 2 (by simp [observation,
        YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset]))
    · rw [zero_reg32 s .rax 2 running, zero_reg32 {s with mem := m} .rax 2 running]
      exact ⟨rfl, memory⟩
    · exact return_peer memory running (apart false _ 8 (by simp [observation,
        YamuxHeader.X86_64.candidateDataAccess]))
private theorem fetch_peer {layout : Layout} {base : Val} {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b)
    (outside : ∀ i < (image layout).length, base + BitVec.ofNat 64 i ≠ a) :
    fetch layout base t = fetch layout base s := by
  have pc := congrArg Cpu.rip related.1
  have bytes : memoryImage layout base t.mem = memoryImage layout base s.mem := by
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

private theorem step_replay {layout : Layout} {base : Val} {s after patched : Cpu} {event : Event} {a : Val} {b : BitVec 8}
    (current : ObservedStep layout base s after event) (related : RelatedPatch s patched a b)
    (code : ∀ i < (image layout).length, base + BitVec.ofNat 64 i ≠ a)
    (data : ∀ write address n, (write, address, n) ∈ event.2 →
      ∀ i < n, address + BitVec.ofNat 64 i ≠ a) :
    ∃ next, ObservedStep layout base patched next event ∧ RelatedPatch after next a b := by
  cases current with
  | exec site running fetched =>
    have running' : patched.ms = none := (congrArg Cpu.ms related.1).trans running
    have fetched' := (fetch_peer related code).trans fetched
    have observed : observation patched (instructions layout)[site.val] = observation s (instructions layout)[site.val] := by
      rw [related.1, observation_mem]
    refine ⟨step (instructions layout)[site.val] patched, ?_,
      step_patch related running _ (List.getElem_mem site.isLt) data⟩
    rw [← observed]
    exact .exec site running' fetched'

private theorem retires_patch {layout : Layout} {base : Val} {s t : Cpu} {events : List Event}
    (run : Retires layout base events s t) (a : Val) (b : BitVec 8)
    (code : ∀ i < (image layout).length, base + BitVec.ofNat 64 i ≠ a)
    (data : ∀ event ∈ events, ∀ write address n, (write, address, n) ∈ event.2 →
      ∀ i < n, address + BitVec.ofNat 64 i ≠ a)
    (patched : Cpu) (related : RelatedPatch s patched a b) :
    ∃ final, Retires layout base events patched final ∧ RelatedPatch t final a b := by
  induction run generalizing patched with
  | done => exact ⟨patched, .done _, related⟩
  | next current tail ih =>
    obtain ⟨after, stepped, nextRelation⟩ := step_replay current related code
      (data _ List.mem_cons_self)
    obtain ⟨final, trace, finalRelation⟩ := ih
      (fun event member => data event (List.mem_cons_of_mem _ member)) after nextRelation
    exact ⟨final, .next stepped trace, finalRelation⟩

private theorem retires_patches {layout : Layout} {base : Val} {s t : Cpu} {events : List Event}
    (run : Retires layout base events s t) (writes : List (Val × BitVec 8))
    (code : ∀ w ∈ writes, ∀ i < (image layout).length, base + BitVec.ofNat 64 i ≠ w.1)
    (data : ∀ w ∈ writes, ∀ event ∈ events, ∀ write address n, (write, address, n) ∈ event.2 →
      ∀ i < n, address + BitVec.ofNat 64 i ≠ w.1) :
    ∃ final, Retires layout base events (applyStateWrites s writes) final ∧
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

private theorem peers_before {layout : Layout} {base : Val} {s t : Cpu} {events : List Event} (writes : List (Val × BitVec 8))
    (run : Interleaves layout base events (applyStateWrites s writes) t) : Interleaves layout base events s t := by
  induction writes generalizing s with
  | nil => exact run
  | cons w rest ih => exact .peer w.1 w.2 (ih run)

/-- Realize every finite selection of peer stores between fetched instructions. -/
theorem retires_schedule {layout : Layout} {base : Val} {s t : Cpu} {events : List Event}
    (run : Retires layout base events s t)
    (slots : List (List (Val × BitVec 8))) (size : slots.length = events.length + 1)
    (code : ∀ w ∈ slots.flatten, ∀ i < (image layout).length, base + BitVec.ofNat 64 i ≠ w.1)
    (data : ∀ w ∈ slots.flatten, ∀ event ∈ events, ∀ write address n, (write, address, n) ∈ event.2 →
      ∀ i < n, address + BitVec.ofNat 64 i ≠ w.1) :
    ∃ final, Interleaves layout base events s final ∧ StateEq (applyStateWrites t slots.flatten) final := by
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
      have firstCode : ∀ w ∈ first, ∀ i < (image layout).length, base + BitVec.ofNat 64 i ≠ w.1 := by
        intro w member; apply code w; simp [member]
      have firstData : ∀ w ∈ first, ∀ e ∈ event :: rest, ∀ write address n,
          (write, address, n) ∈ e.2 → ∀ i < n, address + BitVec.ofNat 64 i ≠ w.1 := by
        intro w member; apply data w; simp [member]
      have laterCode : ∀ w ∈ later.flatten, ∀ i < (image layout).length, base + BitVec.ofNat 64 i ≠ w.1 := by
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

end Libp2p.ShellPollSet.X86_64
