import Proofs.GsProposalX86_64Steps
import Proofs.VarintLengthX86_64Concurrency

namespace Libp2p.GsProposal.X86_64
open X86
open Libp2p.VarintLength.X86_64 (ReadEq RelatedPatch StateEq applyStateWrites may_readN
  writeN_commute readEq_patch return_mem_change applyStateWrites_append)

private theorem read_peer {s : Cpu} {m : Mem} {a : Val} {b : BitVec 8}
    (memory : ReadEq m (s.mem.write a b)) (address : Val)
    (apart : ∀ i < 8, address + BitVec.ofNat 64 i ≠ a) :
    m.readSize .q address = s.mem.readSize .q address := by
  apply may_readN
  intro i inside
  rw [memory, Mem.read_write_ne _ _ _ _ (apart i inside)]

private theorem return_peer {s : Cpu} {m : Mem} {a : Val} {b : BitVec 8}
    (memory : ReadEq m (s.mem.write a b)) (running : s.ms = none)
    (apart : ∀ i < 8, s.regs.rsp + BitVec.ofNat 64 i ≠ a) :
    RelatedPatch (step ⟨.ret, 1⟩ s) (step ⟨.ret, 1⟩ {s with mem := m}) a b := by
  rw [return_mem_change s m running (read_peer memory _ apart)]
  have same : (step ⟨.ret, 1⟩ s).mem = s.mem := by
    simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.readMem, Cpu.setReg, Regs.get, Cpu.halt]
    split <;> rfl
  exact ⟨rfl, by change ReadEq m ((step ⟨.ret, 1⟩ s).mem.write a b); rw [same]; exact memory⟩

set_option maxHeartbeats 1200000 in
set_option linter.unusedSimpArgs false in
private theorem step_patch {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (live : s.ms = none) (site : Fin instructions.length)
    (apart : ∀ write address n, (write, address, n) ∈ (observation s instructions[site.val]).2 →
      ∀ i < n, address + BitVec.ofNat 64 i ≠ a) :
    RelatedPatch (step instructions[site.val] s) (step instructions[site.val] t) a b := by
  let m := t.mem
  have replace : t = {s with mem := m} := related.1
  have mem : ReadEq m (s.mem.write a b) := related.2
  have liveM : ({s with mem := m} : Cpu).ms = none := live
  rw [replace]
  have n : site.val < 13 := site.isLt
  have options : site.val = 0 ∨ site.val = 1 ∨ site.val = 2 ∨ site.val = 3 ∨ site.val = 4 ∨ site.val = 5 ∨ site.val = 6 ∨ site.val = 7 ∨ site.val = 8 ∨ site.val = 9 ∨ site.val = 10 ∨ site.val = 11 ∨ site.val = 12 := by omega
  rcases options with p | p | p | p | p | p | p | p | p | p | p | p | p
  · have e : site = ⟨0, by decide⟩ := Fin.eq_of_val_eq p
    subst site
    simp only [show (0 : Nat) < instructions.length from by decide, ← getElem!_pos] at apart ⊢
    rw [step_zero s live, step_zero {s with mem := m} liveM]
    have data := apart false (config s + 640) 8 (by
      simp [observation, instructions, sites, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, Scale.toVal,
        config, input, output])
    have value := read_peer mem (config s + 640) data
    unfold effect
    dsimp only [Fin.isValue, config, input, v12, v13, index] at value ⊢
    rw [value]
    exact ⟨rfl, mem⟩
  · have e : site = ⟨1, by decide⟩ := Fin.eq_of_val_eq p
    subst site
    simp only [show (1 : Nat) < instructions.length from by decide, ← getElem!_pos] at apart ⊢
    rw [step_one s live, step_one {s with mem := m} liveM]
    have data := apart false (config s + 688) 8 (by
      simp [observation, instructions, sites, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, Scale.toVal,
        config, input, output])
    have value := read_peer mem (config s + 688) data
    unfold effect
    dsimp only [Fin.isValue, config, input, v12, v13, index] at value ⊢
    rw [value]
    exact ⟨rfl, mem⟩
  · have e : site = ⟨2, by decide⟩ := Fin.eq_of_val_eq p
    subst site
    simp only [show (2 : Nat) < instructions.length from by decide, ← getElem!_pos] at apart ⊢
    rw [step_two s live, step_two {s with mem := m} liveM]
    exact ⟨rfl, mem⟩
  · have e : site = ⟨3, by decide⟩ := Fin.eq_of_val_eq p
    subst site
    simp only [show (3 : Nat) < instructions.length from by decide, ← getElem!_pos] at apart ⊢
    rw [step_three s live, step_three {s with mem := m} liveM]
    have data := apart false (input s) 8 (by
      simp [observation, instructions, sites, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, Scale.toVal,
        config, input, output])
    have value := read_peer mem (input s) data
    unfold effect
    dsimp only [Fin.isValue, config, input, v12, v13, index] at value ⊢
    rw [value]
    exact ⟨rfl, mem⟩
  · have e : site = ⟨4, by decide⟩ := Fin.eq_of_val_eq p
    subst site
    simp only [show (4 : Nat) < instructions.length from by decide, ← getElem!_pos] at apart ⊢
    rw [step_four s live, step_four {s with mem := m} liveM]
    exact ⟨rfl, mem⟩
  · have e : site = ⟨5, by decide⟩ := Fin.eq_of_val_eq p
    subst site
    simp only [show (5 : Nat) < instructions.length from by decide, ← getElem!_pos] at apart ⊢
    rw [step_five s live, step_five {s with mem := m} liveM]
    exact ⟨rfl, mem⟩
  · have e : site = ⟨6, by decide⟩ := Fin.eq_of_val_eq p
    subst site
    simp only [show (6 : Nat) < instructions.length from by decide, ← getElem!_pos] at apart ⊢
    rw [step_six s live, step_six {s with mem := m} liveM]
    exact ⟨rfl, mem⟩
  · have e : site = ⟨7, by decide⟩ := Fin.eq_of_val_eq p
    subst site
    simp only [show (7 : Nat) < instructions.length from by decide, ← getElem!_pos] at apart ⊢
    rw [step_seven s live, step_seven {s with mem := m} liveM]
    have data := apart false (s.regs.rcx + s.regs.rax) 8 (by
      simp [observation, instructions, sites, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, Scale.toVal,
        config, input, output])
    have value := read_peer mem (s.regs.rcx + s.regs.rax) data
    unfold effect
    dsimp only [Fin.isValue, config, input, v12, v13, index] at value ⊢
    rw [value]
    exact ⟨rfl, mem⟩
  · have e : site = ⟨8, by decide⟩ := Fin.eq_of_val_eq p
    subst site
    simp only [show (8 : Nat) < instructions.length from by decide, ← getElem!_pos] at apart ⊢
    rw [step_eight s live, step_eight {s with mem := m} liveM]
    have data := apart false (s.regs.rcx + s.regs.rax + 8) 8 (by
      simp [observation, instructions, sites, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, Scale.toVal,
        config, input, output])
    have value := read_peer mem (s.regs.rcx + s.regs.rax + 8) data
    unfold effect
    dsimp only [Fin.isValue, config, input, v12, v13, index] at value ⊢
    rw [value]
    exact ⟨rfl, mem⟩
  · have e : site = ⟨9, by decide⟩ := Fin.eq_of_val_eq p
    subst site
    simp only [show (9 : Nat) < instructions.length from by decide, ← getElem!_pos] at apart ⊢
    rw [step_nine s live, step_nine {s with mem := m} liveM]
    have data := apart true (output s) 8 (by
      simp [observation, instructions, sites, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, Scale.toVal,
        config, input, output])
    exact ⟨rfl, writeN_commute mem (output s) s.regs.r8 8
      (fun j hj => (data j hj).symm)⟩
  · have e : site = ⟨10, by decide⟩ := Fin.eq_of_val_eq p
    subst site
    simp only [show (10 : Nat) < instructions.length from by decide, ← getElem!_pos] at apart ⊢
    rw [step_ten s live, step_ten {s with mem := m} liveM]
    have data := apart true (output s + 8) 8 (by
      simp [observation, instructions, sites, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, Scale.toVal,
        config, input, output])
    exact ⟨rfl, writeN_commute mem (output s + 8) s.regs.r9 8
      (fun j hj => (data j hj).symm)⟩
  · have e : site = ⟨11, by decide⟩ := Fin.eq_of_val_eq p
    subst site
    simp only [show (11 : Nat) < instructions.length from by decide, ← getElem!_pos] at apart ⊢
    rw [step_eleven s live, step_eleven {s with mem := m} liveM]
    exact ⟨rfl, mem⟩
  · have e : site = ⟨12, by decide⟩ := Fin.eq_of_val_eq p
    subst site
    simp only [show (12 : Nat) < instructions.length from by decide, ← getElem!_pos] at apart ⊢
    change RelatedPatch (step ⟨.ret, 1⟩ s) (step ⟨.ret, 1⟩ {s with mem := m}) a b
    exact return_peer mem live (apart false _ 8 (by simp [observation, instructions, sites,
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

end Libp2p.GsProposal.X86_64
