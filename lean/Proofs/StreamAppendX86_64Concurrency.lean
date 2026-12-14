import Proofs.StreamAppendX86_64Suffix
import Proofs.VarintLengthX86_64Concurrency

namespace Libp2p.StreamAppend.X86_64
open X86
open Libp2p.ShellSize.X86_64 (mov_load mov_store zero_reg32)
open Libp2p.VarintLength.X86_64 (ReadEq RelatedPatch StateEq applyStateWrites may_readN
  writeN_commute readEq_patch return_mem_change applyStateWrites_append)

private theorem read_peer {s : Cpu} {m : Mem} {a : Val} {b : BitVec 8}
    (memory : ReadEq m (s.mem.write a b)) (address : Val)
    (apart : ∀ i < 8, address + BitVec.ofNat 64 i ≠ a) :
    m.readSize .q address = s.mem.readSize .q address := by
  apply may_readN
  intro i inside
  rw [memory, Mem.read_write_ne _ _ _ _ (apart i inside)]

private theorem load_peer {s : Cpu} {m : Mem} {a : Val} {b : BitVec 8}
    (memory : ReadEq m (s.mem.write a b)) (running : s.ms = none)
    (dst base : GPR) (disp : Val) (width : Nat)
    (apart : ∀ i < 8, s.regs.get base + disp + BitVec.ofNat 64 i ≠ a) :
    RelatedPatch (step ⟨.mov .q (.reg dst) (.mem {base := some base, disp}), width⟩ s)
      (step ⟨.mov .q (.reg dst) (.mem {base := some base, disp}), width⟩ {s with mem := m}) a b := by
  have value := read_peer memory _ apart
  rw [mov_load s dst base disp width running, mov_load {s with mem := m} dst base disp width running]
  change RelatedPatch _ ((s.setReg .q dst (m.readSize .q (s.regs.get base + disp))).setRip
    (s.rip + BitVec.ofNat 64 width) |> fun next => {next with mem := m}) a b
  rw [value]
  exact ⟨rfl, memory⟩

private theorem store_peer {s : Cpu} {m : Mem} {a : Val} {b : BitVec 8}
    (memory : ReadEq m (s.mem.write a b)) (running : s.ms = none)
    (src base : GPR) (disp : Val) (width : Nat)
    (apart : ∀ i < 8, s.regs.get base + disp + BitVec.ofNat 64 i ≠ a) :
    RelatedPatch (step ⟨.mov .q (.mem {base := some base, disp}) (.reg src), width⟩ s)
      (step ⟨.mov .q (.mem {base := some base, disp}) (.reg src), width⟩ {s with mem := m}) a b := by
  rw [mov_store s src base disp width running, mov_store {s with mem := m} src base disp width running]
  exact ⟨rfl, writeN_commute memory _ _ _ (fun i hi => (apart i hi).symm)⟩

private theorem return_peer {s : Cpu} {m : Mem} {a : Val} {b : BitVec 8}
    (memory : ReadEq m (s.mem.write a b)) (running : s.ms = none)
    (apart : ∀ i < 8, s.regs.rsp + BitVec.ofNat 64 i ≠ a) :
    RelatedPatch (step ⟨.ret, 1⟩ s) (step ⟨.ret, 1⟩ {s with mem := m}) a b := by
  rw [return_mem_change s m running (read_peer memory _ apart)]
  have same : (step ⟨.ret, 1⟩ s).mem = s.mem := by
    simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.readMem, Cpu.setReg, Regs.get, Cpu.halt]
    split <;> rfl
  exact ⟨rfl, by change ReadEq m ((step ⟨.ret, 1⟩ s).mem.write a b); rw [same]; exact memory⟩


private theorem indexedReadPatch {s : Cpu} {m : Mem} {a : Val} {b : BitVec 8}
    (memory : ReadEq m (s.mem.write a b)) (live : s.ms = none)
    (safe : ∀ i < 8, s.regs.rdi + s.regs.rsi + 8#64 + BitVec.ofNat 64 i ≠ a) :
    RelatedPatch (step instructions[5]! s) (step instructions[5]! {s with mem := m}) a b := by
  rw [indexed_load s live, indexed_load {s with mem := m} live]
  have value := read_peer memory _ safe
  change RelatedPatch _ (advanceReg {s with mem := m} .rax
    (m.readSize .q (s.regs.rdi + s.regs.rsi + 8#64)) 5) a b
  rw [value]
  exact ⟨rfl,memory⟩

private theorem indexedWritePatch {s : Cpu} {m : Mem} {a : Val} {b : BitVec 8}
    (memory : ReadEq m (s.mem.write a b)) (live : s.ms = none)
    (safe : ∀ i < 8, s.regs.rdi + s.regs.rcx + BitVec.ofNat 64 i ≠ a) :
    RelatedPatch (step instructions[10]! s) (step instructions[10]! {s with mem := m}) a b := by
  rw [indexed_store s live, indexed_store {s with mem := m} live]
  exact ⟨rfl,writeN_commute memory _ _ _ (fun i hi => (safe i hi).symm)⟩

set_option maxHeartbeats 9000000 in
set_option linter.unusedSimpArgs false in
private theorem step_patch {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (running : s.ms = none)
    (inst : Instr) (leaf : inst ∈ instructions)
    (apart : ∀ write address n, (write, address, n) ∈ (observation s inst).2 →
      ∀ i < n, address + BitVec.ofNat 64 i ≠ a) :
    RelatedPatch (step inst s) (step inst t) a b := by
  let m := t.mem
  have clean : t = {s with mem := m} := related.1
  have memory : ReadEq m (s.mem.write a b) := related.2
  rw [clean]
  simp only [instructions, sites, List.map_cons, List.map_nil, Prod.snd,
    List.mem_cons, List.not_mem_nil, or_false] at leaf
  rcases leaf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact load_peer memory running .rdx .rsi 0 3 (apart false _ 8 (by simp [observation,YamuxHeader.X86_64.candidateDataAccess,
      YamuxHeader.X86_64.operandAccess,Ea.addr,Ea.offset,Scale.toVal,Regs.get,Size.bytes]))
  · exact load_peer memory running .rsi .rsi 8 4 (apart false _ 8 (by simp [observation,YamuxHeader.X86_64.candidateDataAccess,
      YamuxHeader.X86_64.operandAccess,Ea.addr,Ea.offset,Scale.toVal,Regs.get,Size.bytes]))
  · rw [sumStep_eq s .rdx .rdi 3 running, sumStep_eq {s with mem := m} .rdx .rdi 3 running]
    exact ⟨rfl,memory⟩
  · exact load_peer memory running .rcx .rdx 96 4 (apart false _ 8 (by simp [observation,YamuxHeader.X86_64.candidateDataAccess,
      YamuxHeader.X86_64.operandAccess,Ea.addr,Ea.offset,Scale.toVal,Regs.get,Size.bytes]))
  · exact load_peer memory running .r8 .rdx 104 4 (apart false _ 8 (by simp [observation,YamuxHeader.X86_64.candidateDataAccess,
      YamuxHeader.X86_64.operandAccess,Ea.addr,Ea.offset,Scale.toVal,Regs.get,Size.bytes]))
  · exact indexedReadPatch memory running (apart false _ 8 (by simp [observation,YamuxHeader.X86_64.candidateDataAccess,
      YamuxHeader.X86_64.operandAccess,Ea.addr,Ea.offset,Scale.toVal,Regs.get,Size.bytes]))
  · rw [ShellSize.X86_64.compare_immediate s .rcx (-1) 4 running,
      ShellSize.X86_64.compare_immediate {s with mem := m} .rcx (-1) 4 running]
    exact ⟨rfl,memory⟩
  · by_cases take : Cc.eval .ne s.flags = true
    · by_cases ok : canonical (s.rip + 2#64 + 6#64) = true <;>
        simp [step,Cpu.stopped,running,Op.lockIllegal,Op.anyLocked,Op.lockable,
          Cpu.setRipChecked,Cpu.setRip,Cpu.halt,take,ok,RelatedPatch,memory]
    · simp [step,Cpu.stopped,running,Op.lockIllegal,Op.anyLocked,Op.lockable,
        Cpu.setRipChecked,Cpu.setRip,Cpu.halt,take,RelatedPatch,memory]
  · exact store_peer memory running .rsi .rdx 88 4 (apart true _ 8 (by simp [observation,YamuxHeader.X86_64.candidateDataAccess,
      YamuxHeader.X86_64.operandAccess,Ea.addr,Ea.offset,Scale.toVal,Regs.get,Size.bytes]))
  · by_cases ok : canonical (s.rip + 2#64 + 4#64) = true <;>
      simp [step,Cpu.stopped,running,Op.lockIllegal,Op.anyLocked,Op.lockable,
        Cpu.setRipChecked,Cpu.setRip,Cpu.halt,ok,RelatedPatch,memory]
  · exact indexedWritePatch memory running (apart true _ 8 (by simp [observation,YamuxHeader.X86_64.candidateDataAccess,
      YamuxHeader.X86_64.operandAccess,Ea.addr,Ea.offset,Scale.toVal,Regs.get,Size.bytes]))
  · exact store_peer memory running .rsi .rdx 96 4 (apart true _ 8 (by simp [observation,YamuxHeader.X86_64.candidateDataAccess,
      YamuxHeader.X86_64.operandAccess,Ea.addr,Ea.offset,Scale.toVal,Regs.get,Size.bytes]))
  · rw [sumStep_eq s .r8 .rax 3 running, sumStep_eq {s with mem := m} .r8 .rax 3 running]
    exact ⟨rfl,memory⟩
  · exact store_peer memory running .r8 .rdx 104 4 (apart true _ 8 (by simp [observation,YamuxHeader.X86_64.candidateDataAccess,
      YamuxHeader.X86_64.operandAccess,Ea.addr,Ea.offset,Scale.toVal,Regs.get,Size.bytes]))
  · rw [zero_reg32 s .rax 2 running, zero_reg32 {s with mem := m} .rax 2 running]
    exact ⟨rfl,memory⟩
  · exact return_peer memory running (apart false _ 8 (by simp [observation,
      YamuxHeader.X86_64.candidateDataAccess]))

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
    (current : Retired base s after event) (related : RelatedPatch s patched a b)
    (code : ∀ i < image.length, base + BitVec.ofNat 64 i ≠ a)
    (data : ∀ write address n, (write, address, n) ∈ event.2 →
      ∀ i < n, address + BitVec.ofNat 64 i ≠ a) :
    ∃ next, Retired base patched next event ∧ RelatedPatch after next a b := by
  cases current with
  | exec site running fetched =>
    have running' : patched.ms = none := (congrArg Cpu.ms related.1).trans running
    have fetched' := (fetch_peer related code).trans fetched
    have observed : observation patched instructions[site.val] = observation s instructions[site.val] := by
      rw [related.1, observation_mem]
    refine ⟨step instructions[site.val] patched, ?_,
      step_patch related running _ (List.getElem_mem site.isLt) data⟩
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

/-- Realize every finite selection of peer stores between fetched instructions. -/
theorem retires_schedule {base : Val} {s t : Cpu} {events : List Event}
    (run : Retires base events s t)
    (slots : List (List (Val × BitVec 8))) (size : slots.length = events.length + 1)
    (code : ∀ w ∈ slots.flatten, ∀ i < image.length, base + BitVec.ofNat 64 i ≠ w.1)
    (data : ∀ w ∈ slots.flatten, ∀ event ∈ events, ∀ write address n, (write, address, n) ∈ event.2 →
      ∀ i < n, address + BitVec.ofNat 64 i ≠ w.1) :
    ∃ final, Interleaves base events slots s final ∧ StateEq (applyStateWrites t slots.flatten) final := by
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
        exact ⟨applyStateWrites _ first, .done _ first,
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
        have all := Interleaves.cpu firstStep scheduled
        have combined := VarintLength.X86_64.StateEq.trans
          (VarintLength.X86_64.StateEq.writes middleEq later.flatten) scheduledEq
        exact ⟨final, all, by simpa [List.flatten_cons, applyStateWrites_append] using combined⟩

end Libp2p.StreamAppend.X86_64
