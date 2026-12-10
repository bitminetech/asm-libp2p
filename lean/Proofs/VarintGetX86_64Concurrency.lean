import Proofs.VarintGetX86_64Call
import Proofs.VarintPutX86_64Concurrency

namespace Libp2p.VarintGet.X86_64

open X86
open VarintPut.X86_64 (ReadEq RelatedPatch writeN_commute return_mem_change applyStateWrites StateEq
  applyStateWrites_append)
open ShellSize.X86_64 (mov_load mov_store)

def Avoids (address : Val) (event : Observation) : Prop :=
  ∀ access ∈ event.accesses, ¬Region access.address access.width address

theorem Avoids.read {a : Val} {e : Observation} (away : Avoids a e) {address : Val} {width : Nat}
    (h : e.read = some (address, width)) (i : Nat) (inside : i < width) :
    address + BitVec.ofNat 64 i ≠ a := by
  intro eq
  have mem : Access.mk address width false ∈ e.accesses := by
    unfold Observation.accesses
    simp [h]
  exact away _ mem ⟨i, inside, eq.symm⟩

theorem Avoids.write {a : Val} {e : Observation} (away : Avoids a e) {address : Val} {width : Nat}
    (h : e.write = some (address, width)) (i : Nat) (inside : i < width) :
    a ≠ address + BitVec.ofNat 64 i := by
  intro eq
  have mem : Access.mk address width true ∈ e.accesses := by
    unfold Observation.accesses
    simp [h]
  exact away _ mem ⟨i, inside, eq⟩

theorem fetch_member {base : Val} {s : Cpu} {inst : Instr} (fetched : fetch base s = some inst) :
    inst ∈ instructions := by
  unfold fetch at fetched
  dsimp only at fetched
  split at fetched
  · have hit := Option.map_eq_some_iff.mp fetched
    obtain ⟨site, found, same⟩ := hit
    exact List.mem_map.mpr ⟨site, List.mem_of_find?_eq_some found, same⟩
  · cases fetched

theorem observe_mem (s : Cpu) (m : Mem) (i : Instr) :
    observe {s with mem := m} i = observe s i := by
  unfold observe
  split <;> rfl

theorem fetch_peer {base : Val} {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (away : ¬Region base image.length a) :
    fetch base t = fetch base s := by
  have pc := congrArg Cpu.rip related.1
  have bytes : memoryImage base t.mem = memoryImage base s.mem := by
    unfold memoryImage
    apply List.map_congr_left
    intro i member
    rw [related.2, Mem.read_write_ne _ _ _ _ (fun eq => away ⟨i, List.mem_range.mp member, eq.symm⟩)]
  unfold fetch
  rw [pc, bytes]

private theorem peer_read {m : Mem} {s : Cpu} {a : Val} {b : BitVec 8}
    (same : ReadEq m (s.mem.write a b)) (p : Val) (n : Nat)
    (away : ∀ i, i < n → p + BitVec.ofNat 64 i ≠ a) : m.readN p n = s.mem.readN p n := by
  apply Mem.readN_congr
  intro i inside
  rw [same, Mem.read_write_ne _ _ _ _ (away i inside)]

private theorem moveLoad_peer {s t : Cpu} {a : Val} {b : BitVec 8} (dst : GPR) (disp : Val) (len : Nat)
    (related : RelatedPatch s t a b) (run : s.ms = none)
    (away : Avoids a (observe s ⟨.mov .q (.reg dst) (.mem {base := some .rsi, disp}), len⟩)) :
    RelatedPatch (step ⟨.mov .q (.reg dst) (.mem {base := some .rsi, disp}), len⟩ s)
      (step ⟨.mov .q (.reg dst) (.mem {base := some .rsi, disp}), len⟩ t) a b := by
  let m := t.mem
  have same : ReadEq m (s.mem.write a b) := related.2
  have observed : (observe s ⟨.mov .q (.reg dst) (.mem {base := some .rsi, disp}), len⟩).read =
      some (s.regs.get .rsi + disp, 8) := by
    simp [observe, Ea.addr, Ea.offset]
  have words : m.readSize .q (s.regs.get .rsi + disp) = s.mem.readSize .q (s.regs.get .rsi + disp) :=
    peer_read same _ 8 (away.read observed)
  rw [related.1, mov_load s _ _ _ _ run, mov_load {s with mem := m} _ _ _ _ run]
  change RelatedPatch
    ((s.setReg .q dst (s.mem.readSize .q (s.regs.get .rsi + disp))).setRip (s.rip + BitVec.ofNat 64 len))
    ((({s with mem := m} : Cpu).setReg .q dst (m.readSize .q (s.regs.get .rsi + disp))).setRip
      (s.rip + BitVec.ofNat 64 len)) a b
  rw [words]
  exact ⟨rfl, same⟩

private theorem loadByte_peer {s t : Cpu} {a : Val} {b : BitVec 8} (related : RelatedPatch s t a b)
    (run : s.ms = none)
    (away : Avoids a (observe s ⟨.movx .zero .d .b .r10 (.mem {base := some .rdi, index := some .r9}), 5⟩)) :
    RelatedPatch
      (step ⟨.movx .zero .d .b .r10 (.mem {base := some .rdi, index := some .r9}), 5⟩ s)
      (step ⟨.movx .zero .d .b .r10 (.mem {base := some .rdi, index := some .r9}), 5⟩ t) a b := by
  let m := t.mem
  have same : ReadEq m (s.mem.write a b) := related.2
  have observed : (observe s ⟨.movx .zero .d .b .r10
      (.mem {base := some .rdi, index := some .r9}), 5⟩).read =
        some (s.regs.get .rdi + s.regs.get .r9, 1) := by
    simp [observe, Ea.addr, Ea.offset, Scale.toVal]
  have bytes : m.readSize .b (s.regs.get .rdi + s.regs.get .r9) =
      s.mem.readSize .b (s.regs.get .rdi + s.regs.get .r9) := peer_read same _ 1 (away.read observed)
  rw [related.1, load_prefix s run, load_prefix {s with mem := m} run]
  change RelatedPatch ((s.setReg .d .r10 (Value.trunc .b
    (s.mem.readSize .b (s.regs.get .rdi + s.regs.get .r9)))).setRip (s.rip + 5))
    ((({s with mem := m} : Cpu).setReg .d .r10 (Value.trunc .b
    (m.readSize .b (s.regs.get .rdi + s.regs.get .r9)))).setRip (s.rip + 5)) a b
  rw [bytes]
  exact ⟨rfl, same⟩

private theorem moveStore_peer {s t : Cpu} {a : Val} {b : BitVec 8} (src : GPR) (disp : Val) (len : Nat)
    (related : RelatedPatch s t a b) (run : s.ms = none)
    (away : Avoids a (observe s ⟨.mov .q (.mem {base := some .rdx, disp}) (.reg src), len⟩)) :
    RelatedPatch (step ⟨.mov .q (.mem {base := some .rdx, disp}) (.reg src), len⟩ s)
      (step ⟨.mov .q (.mem {base := some .rdx, disp}) (.reg src), len⟩ t) a b := by
  let m := t.mem
  have same : ReadEq m (s.mem.write a b) := related.2
  have observed : (observe s ⟨.mov .q (.mem {base := some .rdx, disp}) (.reg src), len⟩).write =
      some (s.regs.get .rdx + disp, 8) := by simp [observe, Ea.addr, Ea.offset]
  rw [related.1, mov_store s _ _ _ _ run, mov_store {s with mem := m} _ _ _ _ run]
  exact ⟨rfl, writeN_commute same _ _ _ (away.write observed)⟩

private theorem ret_peer {s t : Cpu} {a : Val} {b : BitVec 8} (related : RelatedPatch s t a b)
    (run : s.ms = none) (away : Avoids a (observe s ⟨.ret, 1⟩)) :
    RelatedPatch (step ⟨.ret, 1⟩ s) (step ⟨.ret, 1⟩ t) a b := by
  let m := t.mem
  have same : ReadEq m (s.mem.write a b) := related.2
  have word : m.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp :=
    peer_read same _ 8 (away.read rfl)
  rw [related.1, return_mem_change s m run word]
  refine ⟨rfl, ?_⟩
  have preserved : (step ⟨.ret, 1⟩ s).mem = s.mem := by
    simp [step, Cpu.stopped, Op.lockIllegal, run, Cpu.readMem, Cpu.setReg, Regs.get, Cpu.halt]
    split <;> rfl
  change ReadEq m ((step ⟨.ret, 1⟩ s).mem.write a b)
  rw [preserved]
  exact same

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 800000 in
theorem step_peer {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (run : s.ms = none) (inst : Instr)
    (leaf : inst ∈ instructions) (away : Avoids a (observe s inst)) :
    RelatedPatch (step inst s) (step inst t) a b := by
  simp only [instructions, sites, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at leaf
  rcases leaf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl
  · exact moveLoad_peer _ _ _ related run away
  · exact moveLoad_peer _ _ _ related run away
  · rw [related.1, ShellSize.X86_64.zero_reg32 s _ _ run,
      ShellSize.X86_64.zero_reg32 {s with mem := t.mem} _ _ run]
    exact ⟨rfl, related.2⟩
  · rw [related.1, ShellSize.X86_64.zero_reg32 s _ _ run,
      ShellSize.X86_64.zero_reg32 {s with mem := t.mem} _ _ run]
    exact ⟨rfl, related.2⟩
  · rw [related.1, ShellSize.X86_64.zero_reg32 s _ _ run,
      ShellSize.X86_64.zero_reg32 {s with mem := t.mem} _ _ run]
    exact ⟨rfl, related.2⟩
  · rw [related.1, compare_extent s run,
      compare_extent {s with mem := t.mem} run]
    exact ⟨rfl, related.2⟩
  · rw [related.1, ShellSize.X86_64.conditional_branch s _ _ _ run,
      ShellSize.X86_64.conditional_branch {s with mem := t.mem} _ _ _ run]
    split
    · unfold Cpu.setRipChecked
      split <;> (simp only [Cpu.halt, run] <;> exact ⟨rfl, related.2⟩)
    · exact ⟨rfl, related.2⟩
  · exact loadByte_peer related run away
  · rw [related.1, increment s _ _ run,
      increment {s with mem := t.mem} _ _ run]
    exact ⟨rfl, related.2⟩
  · rw [related.1, cmp_imm s _ _ _ _ run,
      cmp_imm {s with mem := t.mem} _ _ _ _ run]
    exact ⟨rfl, related.2⟩
  · rw [related.1, ShellSize.X86_64.conditional_branch s _ _ _ run,
      ShellSize.X86_64.conditional_branch {s with mem := t.mem} _ _ _ run]
    split
    · unfold Cpu.setRipChecked
      split <;> (simp only [Cpu.halt, run] <;> exact ⟨rfl, related.2⟩)
    · exact ⟨rfl, related.2⟩
  · rw [related.1, mov_d s _ _ run,
      mov_d {s with mem := t.mem} _ _ run]
    exact ⟨rfl, related.2⟩
  · rw [related.1, and_d s _ _ _ run,
      and_d {s with mem := t.mem} _ _ _ run]
    exact ⟨rfl, related.2⟩
  · rw [related.1, shift_rax s run,
      shift_rax {s with mem := t.mem} run]
    unfold shifted
    split <;> exact ⟨rfl, related.2⟩
  · rw [related.1, ShellSize.X86_64.add_reg s _ _ _ run,
      ShellSize.X86_64.add_reg {s with mem := t.mem} _ _ _ run]
    exact ⟨rfl, related.2⟩
  · rw [related.1, add_d s _ _ _ run,
      add_d {s with mem := t.mem} _ _ _ run]
    exact ⟨rfl, related.2⟩
  · rw [related.1, test_imm s _ _ _ _ run,
      test_imm {s with mem := t.mem} _ _ _ _ run]
    exact ⟨rfl, related.2⟩
  · rw [related.1, ShellSize.X86_64.conditional_branch s _ _ _ run,
      ShellSize.X86_64.conditional_branch {s with mem := t.mem} _ _ _ run]
    split
    · unfold Cpu.setRipChecked
      split <;> (simp only [Cpu.halt, run] <;> exact ⟨rfl, related.2⟩)
    · exact ⟨rfl, related.2⟩
  · rw [related.1, jump_relative s _ _ run,
      jump_relative {s with mem := t.mem} _ _ run]
    unfold Cpu.setRipChecked
    split <;> (simp only [Cpu.halt, run] <;> exact ⟨rfl, related.2⟩)
  · rw [related.1, test_same s _ _ _ run,
      test_same {s with mem := t.mem} _ _ _ run]
    exact ⟨rfl, related.2⟩
  · rw [related.1, ShellSize.X86_64.conditional_branch s _ _ _ run,
      ShellSize.X86_64.conditional_branch {s with mem := t.mem} _ _ _ run]
    split
    · unfold Cpu.setRipChecked
      split <;> (simp only [Cpu.halt, run] <;> exact ⟨rfl, related.2⟩)
    · exact ⟨rfl, related.2⟩
  · rw [related.1, and_d s _ _ _ run,
      and_d {s with mem := t.mem} _ _ _ run]
    exact ⟨rfl, related.2⟩
  · rw [related.1, cmp_imm s _ _ _ _ run,
      cmp_imm {s with mem := t.mem} _ _ _ _ run]
    exact ⟨rfl, related.2⟩
  · rw [related.1, ShellSize.X86_64.conditional_branch s _ _ _ run,
      ShellSize.X86_64.conditional_branch {s with mem := t.mem} _ _ _ run]
    split
    · unfold Cpu.setRipChecked
      split <;> (simp only [Cpu.halt, run] <;> exact ⟨rfl, related.2⟩)
    · exact ⟨rfl, related.2⟩
  · rw [related.1, cmp_imm s _ _ _ _ run,
      cmp_imm {s with mem := t.mem} _ _ _ _ run]
    exact ⟨rfl, related.2⟩
  · rw [related.1, ShellSize.X86_64.conditional_branch s _ _ _ run,
      ShellSize.X86_64.conditional_branch {s with mem := t.mem} _ _ _ run]
    split
    · unfold Cpu.setRipChecked
      split <;> (simp only [Cpu.halt, run] <;> exact ⟨rfl, related.2⟩)
    · exact ⟨rfl, related.2⟩
  · rw [related.1, ShellSize.X86_64.zero_reg32 s _ _ run,
      ShellSize.X86_64.zero_reg32 {s with mem := t.mem} _ _ run]
    exact ⟨rfl, related.2⟩
  · rw [related.1, ShellSize.X86_64.mov_imm s _ _ _ _ run,
      ShellSize.X86_64.mov_imm {s with mem := t.mem} _ _ _ _ run]
    exact ⟨rfl, related.2⟩
  · rw [related.1, jump_relative s _ _ run,
      jump_relative {s with mem := t.mem} _ _ run]
    unfold Cpu.setRipChecked
    split <;> (simp only [Cpu.halt, run] <;> exact ⟨rfl, related.2⟩)
  · rw [related.1, ShellSize.X86_64.zero_reg32 s _ _ run,
      ShellSize.X86_64.zero_reg32 {s with mem := t.mem} _ _ run]
    exact ⟨rfl, related.2⟩
  · rw [related.1, ShellSize.X86_64.zero_reg32 s _ _ run,
      ShellSize.X86_64.zero_reg32 {s with mem := t.mem} _ _ run]
    exact ⟨rfl, related.2⟩
  · exact moveStore_peer _ _ _ related run away
  · exact moveStore_peer _ _ _ related run away
  · rw [related.1, ShellSize.X86_64.zero_reg32 s _ _ run,
      ShellSize.X86_64.zero_reg32 {s with mem := t.mem} _ _ run]
    exact ⟨rfl, related.2⟩
  · exact ret_peer related run away

abbrev PeerWrite := Val × BitVec 8

def Disjoint (base : Val) (events : List Observation) (write : PeerWrite) : Prop :=
  ¬Region base image.length write.1 ∧ ∀ event ∈ events, Avoids write.1 event

theorem FirstReturn.patch {base stop : Val} {s t : Cpu} {events : List Observation}
    (run : FirstReturn base stop s events t) (w : PeerWrite) (apart : Disjoint base events w)
    (start : Cpu) (initial : RelatedPatch s start w.1 w.2) :
    ∃ final, FirstReturn base stop start events final ∧ RelatedPatch t final w.1 w.2 := by
  induction run generalizing start with
  | done _ atReturn =>
    exact ⟨start, .done _ ((congrArg Cpu.rip initial.1).trans atReturn), initial⟩
  | @next s t inst tail before running fetched _ ih =>
    have patched := step_peer initial running inst (fetch_member fetched) (apart.2 _ (by simp))
    have nextApart : Disjoint base tail w :=
      ⟨apart.1, fun e member => apart.2 e (List.mem_cons_of_mem _ member)⟩
    obtain ⟨final, rest, endPatch⟩ := ih nextApart _ patched
    have pc := congrArg Cpu.rip initial.1
    have before' : start.rip ≠ stop := fun eq => before (pc.symm.trans eq)
    have running' : start.ms = none := (congrArg Cpu.ms initial.1).trans running
    have fetched' := (fetch_peer initial apart.1).trans fetched
    have seen : observe start inst = observe s inst :=
      (congrArg (fun st => observe st inst) initial.1).trans (observe_mem _ _ _)
    exact ⟨final, seen ▸ FirstReturn.next before' running' fetched' rest, endPatch⟩

theorem FirstReturn.patchAll {base stop : Val} {s t : Cpu} {events : List Observation}
    (run : FirstReturn base stop s events t) (writes : List PeerWrite)
    (apart : ∀ w ∈ writes, Disjoint base events w) :
    ∃ final, FirstReturn base stop (applyStateWrites s writes) events final ∧
      StateEq (applyStateWrites t writes) final := by
  induction writes generalizing s t with
  | nil => exact ⟨t, run, StateEq.refl t⟩
  | cons w tail ih =>
    let start := {s with mem := s.mem.write w.1 w.2}
    obtain ⟨middle, replay, related⟩ := run.patch w (apart w (by simp)) start ⟨rfl, fun _ => rfl⟩
    obtain ⟨endState, rest, same⟩ := ih replay (fun z member => apart z (by simp [member]))
    have first : StateEq {t with mem := t.mem.write w.1 w.2} middle := related
    exact ⟨endState, rest, (first.writes tail).trans same⟩

inductive ScheduledReturn (base stop : Val) : Cpu → List Observation → Cpu → Prop where
  | done (s : Cpu) (returned : s.rip = stop) : ScheduledReturn base stop s [] s
  | cpu {s t : Cpu} {inst : Instr} {events : List Observation}
      (before : s.rip ≠ stop) (running : s.ms = none) (fetched : fetch base s = some inst)
      (rest : ScheduledReturn base stop (step inst s) events t) :
      ScheduledReturn base stop s (observe s inst :: events) t
  | peer {s t : Cpu} {events : List Observation} (before : s.rip ≠ stop) (w : PeerWrite)
      (apart : Disjoint base events w)
      (rest : ScheduledReturn base stop {s with mem := s.mem.write w.1 w.2} events t) :
      ScheduledReturn base stop s events t

private theorem peers_before {base stop : Val} {s t : Cpu} {events : List Observation}
    (writes : List PeerWrite) (before : s.rip ≠ stop) (apart : ∀ w ∈ writes, Disjoint base events w)
    (run : ScheduledReturn base stop (applyStateWrites s writes) events t) :
    ScheduledReturn base stop s events t := by
  induction writes generalizing s with
  | nil => exact run
  | cons w tail ih =>
    exact .peer before w (apart w (by simp)) (ih before (fun z member => apart z (by simp [member])) run)

theorem FirstReturn.uncons {base stop : Val} {s t : Cpu} {event : Observation} {events : List Observation}
    (run : FirstReturn base stop s (event :: events) t) :
    ∃ inst, s.rip ≠ stop ∧ s.ms = none ∧ fetch base s = some inst ∧
      observe s inst = event ∧ FirstReturn base stop (step inst s) events t := by
  cases run with
  | next before running fetched rest => exact ⟨_, before, running, fetched, rfl, rest⟩

theorem FirstReturn.schedule {base stop : Val} {s t : Cpu} {events : List Observation}
    (run : FirstReturn base stop s events t) (slots : List (List PeerWrite))
    (length : slots.length = events.length)
    (apart : ∀ w ∈ slots.flatten, Disjoint base events w) :
    ∃ final, ScheduledReturn base stop s events final ∧ StateEq (applyStateWrites t slots.flatten) final := by
  induction events generalizing s t slots with
  | nil =>
    cases run with
    | done _ atReturn =>
      have empty : slots = [] := List.length_eq_zero_iff.mp length
      subst slots
      exact ⟨_, .done _ atReturn, StateEq.refl _⟩
  | cons event events ih =>
    cases run with
    | @next s t inst events before running fetched rest =>
      cases slots with
      | nil => simp at length
      | cons here later =>
        have hereApart : ∀ w ∈ here, Disjoint base (observe s inst :: events) w :=
          fun w member => apart w (by simp [member])
        have laterApart : ∀ w ∈ later.flatten, Disjoint base events w := by
          intro w member
          obtain ⟨code, touches⟩ := apart w (by simp [member])
          exact ⟨code, fun e h => touches e (List.mem_cons_of_mem _ h)⟩
        obtain ⟨patchedEnd, replay, related⟩ :=
          (FirstReturn.next before running fetched rest).patchAll here hereApart
        obtain ⟨_, patchBefore, patchRunning, patchFetched, seen, patchRest⟩ := replay.uncons
        have eqLength : later.length = events.length := by
          simpa only [List.length_cons, Nat.add_right_cancel_iff] using length
        obtain ⟨final, schedule, relation⟩ := ih patchRest later eqLength laterApart
        have step : ScheduledReturn base stop (applyStateWrites s here) (observe s inst :: events) final :=
          seen ▸ ScheduledReturn.cpu patchBefore patchRunning patchFetched schedule
        have actual := peers_before here before hereApart step
        have finalRelation := (related.writes later.flatten).trans relation
        rw [List.flatten_cons, applyStateWrites_append]
        exact ⟨final, actual, finalRelation⟩

def preservedState (s : Cpu) :=
  (s.regs.rbx, s.regs.rbp, s.regs.rdi, s.regs.rdx, s.regs.r12, s.regs.r13,
    s.regs.r14, s.regs.r15, s.fsBase, s.gsBase, s.xmm, s.mxcsr, s.mmx)

private theorem preserved_checked (s : Cpu) (target : Val) (run : s.ms = none) :
    preservedState (s.setRipChecked target) = preservedState s := by
  unfold Cpu.setRipChecked
  split <;> simp only [Cpu.halt, run] <;> rfl

set_option linter.unusedSimpArgs false in
theorem step_preserved (s : Cpu) (run : s.ms = none) (inst : Instr) (leaf : inst ∈ instructions) :
    preservedState (step inst s) = preservedState s := by
  simp only [instructions, sites, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at leaf
  rcases leaf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl
  · rw [mov_load s _ _ _ _ run]
    rfl
  · rw [mov_load s _ _ _ _ run]
    rfl
  · rw [ShellSize.X86_64.zero_reg32 s _ _ run]
    rfl
  · rw [ShellSize.X86_64.zero_reg32 s _ _ run]
    rfl
  · rw [ShellSize.X86_64.zero_reg32 s _ _ run]
    rfl
  · rw [compare_extent s run]
    rfl
  · rw [ShellSize.X86_64.conditional_branch s _ _ _ run]
    split
    · exact preserved_checked s _ run
    · rfl
  · rw [load_prefix s run]
    rfl
  · rw [increment s _ _ run]
    rfl
  · rw [cmp_imm s _ _ _ _ run]
    rfl
  · rw [ShellSize.X86_64.conditional_branch s _ _ _ run]
    split
    · exact preserved_checked s _ run
    · rfl
  · rw [mov_d s _ _ run]
    rfl
  · rw [and_d s _ _ _ run]
    rfl
  · rw [shift_rax s run]
    unfold shifted
    split <;> rfl
  · rw [ShellSize.X86_64.add_reg s _ _ _ run]
    rfl
  · rw [add_d s _ _ _ run]
    rfl
  · rw [test_imm s _ _ _ _ run]
    rfl
  · rw [ShellSize.X86_64.conditional_branch s _ _ _ run]
    split
    · exact preserved_checked s _ run
    · rfl
  · rw [jump_relative s _ _ run]
    exact preserved_checked s _ run
  · rw [test_same s _ _ _ run]
    rfl
  · rw [ShellSize.X86_64.conditional_branch s _ _ _ run]
    split
    · exact preserved_checked s _ run
    · rfl
  · rw [and_d s _ _ _ run]
    rfl
  · rw [cmp_imm s _ _ _ _ run]
    rfl
  · rw [ShellSize.X86_64.conditional_branch s _ _ _ run]
    split
    · exact preserved_checked s _ run
    · rfl
  · rw [cmp_imm s _ _ _ _ run]
    rfl
  · rw [ShellSize.X86_64.conditional_branch s _ _ _ run]
    split
    · exact preserved_checked s _ run
    · rfl
  · rw [ShellSize.X86_64.zero_reg32 s _ _ run]
    rfl
  · rw [ShellSize.X86_64.mov_imm s _ _ _ _ run]
    rfl
  · rw [jump_relative s _ _ run]
    exact preserved_checked s _ run
  · rw [ShellSize.X86_64.zero_reg32 s _ _ run]
    rfl
  · rw [ShellSize.X86_64.zero_reg32 s _ _ run]
    rfl
  · rw [mov_store s _ _ _ _ run]
    rfl
  · rw [mov_store s _ _ _ _ run]
    rfl
  · rw [ShellSize.X86_64.zero_reg32 s _ _ run]
    rfl
  · simp [step, Cpu.stopped, Op.lockIllegal, run, Cpu.readMem, Cpu.setReg, Regs.get, Cpu.halt]
    split <;> rfl

theorem Run.preserved {base : Val} {s t : Cpu} {events : List Observation}
    (run : Run base s events t) : preservedState t = preservedState s := by
  induction run with
  | done => rfl
  | next running fetched _ ih => exact ih.trans (step_preserved _ running _ (fetch_member fetched))

theorem equal (base : Val) (s : Cpu) (bytes : List UInt8) (call : CallInput base s bytes) :
    ∃ events final,
      FirstReturn base (returnAddress s) s events final ∧ Run base s events final ∧
      final.rip = returnAddress s ∧ final.ms = none ∧ final.regs.get .rax = 0 ∧
      final.regs.get .rsp = s.regs.get .rsp + 8 ∧ preservedState final = preservedState s ∧
      final.mem = resultMemory s bytes ∧
      (∀ a, ¬Output (s.regs.get .rdx) a → final.mem.read a = s.mem.read a) ∧
      events.length ≤ 151 ∧ accesses events = callAccesses s bytes ∧
      ∀ slots : List (List PeerWrite), slots.length = events.length →
        (∀ w ∈ slots.flatten, Disjoint base events w) →
        ∃ ending, ScheduledReturn base (returnAddress s) s events ending ∧
          StateEq (applyStateWrites final slots.flatten) ending := by
  obtain ⟨events, final, returned, run, pc, status, statusCode, stack, mem, frame, bound, trace⟩ :=
    exact_call base s bytes call
  exact ⟨events, final, returned, run, pc, status, statusCode, stack, run.preserved, mem,
    frame, bound, trace, returned.schedule⟩

#print axioms equal

end Libp2p.VarintGet.X86_64
