import Proofs.DecayX86_64
import Proofs.VarintLengthX86_64Concurrency

namespace Libp2p.Decay.X86_64
open X86
open Libp2p.VarintLength.X86_64 (ReadEq RelatedPatch StateEq applyStateWrites may_readN
  writeN_commute applyStateWrites_append)

private def DataSeparate (event : Event) (a : Val) : Prop :=
  ∀ write address n, event.2 = some (write, address, n) →
    ∀ i < n, address + BitVec.ofNat 64 i ≠ a

private theorem read_peer {s : Cpu} {m : Mem} {a : Val} {b : BitVec 8}
    (memory : ReadEq m (s.mem.write a b)) (address : Val)
    (apart : ∀ i < 8, address + BitVec.ofNat 64 i ≠ a) :
    m.readSize .q address = s.mem.readSize .q address := by
  apply may_readN
  intro i inside
  rw [memory, Mem.read_write_ne _ _ _ _ (apart i inside)]

private theorem observe_load (s : Cpu) (dst : XmmReg) (reg : GPR) (n : Nat) :
    (observe s ⟨.vmovsld .q dst {base := some reg}, n⟩).2 = some (false, s.regs.get reg, 8) := by
  change some (false, (s.regs.get reg + 0#64) + 0#64, 8) = _
  simp only [BitVec.add_zero]

private theorem observe_store (s : Cpu) :
    (observe s instructions[11]).2 = some (true, s.regs.rdi, 8) := by
  change some (true, (s.regs.rdi + 0#64) + 0#64, 8) = _
  simp only [BitVec.add_zero]

private theorem step_patch {s : Cpu} {m : Mem} {a : Val} {b : BitVec 8}
    (memory : ReadEq m (s.mem.write a b)) (running : s.ms = none)
    (i : Fin 14) (valid : StepConditions i s)
    (apart : DataSeparate (observe s instructions[i.val]) a) :
    StepConditions i {s with mem := m} ∧
      RelatedPatch (step instructions[i.val] s) (step instructions[i.val] {s with mem := m}) a b := by
  have valid' : StepConditions i {s with mem := m} := by
    refine ⟨valid.floating, valid.branching, ?_⟩
    intro atReturn
    have observed : (observe s instructions[i.val]).2 = some (false, s.regs.rsp, 8) := by
      have selector : i = (13 : Fin 14) := Fin.eq_of_val_eq atReturn
      rw [selector]
      rfl
    change X86.canonical (m.readSize .q s.regs.rsp) = true
    rw [read_peer memory _ (apart false _ 8 observed)]
    exact valid.returning atReturn
  refine ⟨valid', ?_⟩
  rw [instruction_effect i s running valid.floating valid.branching valid.returning,
      instruction_effect i {s with mem := m} running valid'.floating valid'.branching valid'.returning]
  obtain ⟨index, bound⟩ := i
  have choices : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 ∨ index = 5 ∨
      index = 6 ∨ index = 7 ∨ index = 8 ∨ index = 9 ∨ index = 10 ∨ index = 11 ∨ index = 12 ∨ index = 13 :=
    by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have agree := read_peer memory s.regs.rdi (apart false _ 8 (observe_load s .x1 .rdi 4))
    change RelatedPatch ((s.setXmm .x1 ((counter s).setWidth 128)).setRip _)
      (({s with mem := m} : Cpu).setXmm .x1 ((m.readSize .q s.regs.rdi).setWidth 128) |>.setRip _) a b
    rw [agree]
    exact ⟨rfl, memory⟩
  · have agree := read_peer memory s.regs.rsi (apart false _ 8 (observe_load s .x0 .rsi 4))
    change RelatedPatch ((s.setXmm .x0 ((factor s).setWidth 128)).setRip _)
      (({s with mem := m} : Cpu).setXmm .x0 ((m.readSize .q s.regs.rsi).setWidth 128) |>.setRip _) a b
    rw [agree]
    exact ⟨rfl, memory⟩
  · exact ⟨rfl, memory⟩
  · have agree := read_peer memory s.regs.rdx (apart false _ 8 (observe_load s .x2 .rdx 4))
    change RelatedPatch ((s.setXmm .x2 ((threshold s).setWidth 128)).setRip _)
      (({s with mem := m} : Cpu).setXmm .x2 ((m.readSize .q s.regs.rdx).setWidth 128) |>.setRip _) a b
    rw [agree]
    exact ⟨rfl, memory⟩
  · exact ⟨rfl, memory⟩
  · exact ⟨rfl, memory⟩
  · exact ⟨rfl, memory⟩
  · exact ⟨rfl, memory⟩
  · exact ⟨rfl, memory⟩
  · exact ⟨rfl, memory⟩
  · exact ⟨rfl, memory⟩
  · exact ⟨rfl, writeN_commute memory _ _ _ (fun i hi => (apart true _ 8 (observe_store s) i hi).symm)⟩
  · exact ⟨rfl, memory⟩
  · have agree := read_peer memory s.regs.rsp (apart false _ 8 rfl)
    change RelatedPatch ((s.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp))
      (({s with mem := m} : Cpu).setReg .q .rsp (s.regs.rsp + 8) |>.setRip (m.readSize .q s.regs.rsp)) a b
    rw [agree]
    exact ⟨rfl, memory⟩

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
    observe {s with mem := m} inst = observe s inst := by
  cases inst with
  | mk op width => cases op <;> rfl

private theorem step_replay {base : Val} {s after patched : Cpu} {event : Event} {a : Val} {b : BitVec 8}
    (current : ObservedStep base s after event) (related : RelatedPatch s patched a b)
    (code : ∀ i < image.length, base + BitVec.ofNat 64 i ≠ a) (data : DataSeparate event a) :
    ∃ next, ObservedStep base patched next event ∧ RelatedPatch after next a b := by
  cases current with
  | exec site running valid fetched =>
    have fetched' := (fetch_peer related code).trans fetched
    have clean := related.1
    obtain ⟨valid', nextRelated⟩ := step_patch related.2 running site valid data
    refine ⟨step instructions[site.val] patched, ?_, ?_⟩
    · rw [clean] at fetched' ⊢
      rw [← observation_mem s patched.mem instructions[site.val]]
      exact .exec site running valid' fetched'
    · rw [clean]
      exact nextRelated

private theorem retires_patch {base : Val} {s t : Cpu} {events : List Event}
    (run : Retires base events s t) (a : Val) (b : BitVec 8)
    (code : ∀ i < image.length, base + BitVec.ofNat 64 i ≠ a)
    (data : ∀ event ∈ events, DataSeparate event a)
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
    (data : ∀ w ∈ writes, ∀ event ∈ events, DataSeparate event w.1) :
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
    (code : ∀ w ∈ writes, ∀ i < image.length, base + BitVec.ofNat 64 i ≠ w.1)
    (data : ∀ w ∈ writes, ∀ event ∈ events, DataSeparate event w.1)
    (run : Interleaves base events (applyStateWrites s writes) t) : Interleaves base events s t := by
  induction writes generalizing s with
  | nil => exact run
  | cons w rest ih =>
    exact .peer w.1 w.2 (fun i => code w List.mem_cons_self i.val i.isLt)
      (fun e member write address n observed i =>
        data w List.mem_cons_self e member write address n observed i.val i.isLt)
      (ih (fun z member => code z (List.mem_cons_of_mem _ member))
        (fun z member => data z (List.mem_cons_of_mem _ member)) run)

/-- Realize every finite selection of peer stores between fetched instructions. -/
theorem retires_schedule {base : Val} {s t : Cpu} {events : List Event}
    (run : Retires base events s t)
    (slots : List (List (Val × BitVec 8))) (size : slots.length = events.length + 1)
    (code : ∀ w ∈ slots.flatten, ∀ i < image.length, base + BitVec.ofNat 64 i ≠ w.1)
    (data : ∀ w ∈ slots.flatten, ∀ event ∈ events, DataSeparate event w.1) :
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
        exact ⟨applyStateWrites _ first, peers_before first (by simpa using code) (by simp [DataSeparate]) (.done _),
          VarintLength.X86_64.StateEq.refl _⟩
  | cons event rest ih =>
    cases slots with
    | nil => simp at size
    | cons first later =>
      have laterSize : later.length = rest.length + 1 := by simpa using size
      have firstCode : ∀ w ∈ first, ∀ i < image.length, base + BitVec.ofNat 64 i ≠ w.1 := by
        intro w member; apply code w; simp [member]
      have firstData : ∀ w ∈ first, ∀ e ∈ event :: rest, DataSeparate e w.1 := by
        intro w member; apply data w; simp [member]
      have laterCode : ∀ w ∈ later.flatten, ∀ i < image.length, base + BitVec.ofNat 64 i ≠ w.1 := by
        intro w member; apply code w; simp [member]
      have laterData : ∀ w ∈ later.flatten, ∀ e ∈ rest, DataSeparate e w.1 := by
        intro w member e eMember; apply data w <;> simp [member, eMember]
      obtain ⟨middle, replay, middleEq⟩ := retires_patches run first firstCode firstData
      cases replay with
      | next firstStep restSteps =>
        obtain ⟨final, scheduled, scheduledEq⟩ := ih restSteps later laterSize laterCode laterData
        have all := peers_before first firstCode firstData (Interleaves.cpu firstStep scheduled)
        have combined := VarintLength.X86_64.StateEq.trans
          (VarintLength.X86_64.StateEq.writes middleEq later.flatten) scheduledEq
        exact ⟨final, all, by simpa [List.flatten_cons, applyStateWrites_append] using combined⟩

end Libp2p.Decay.X86_64
