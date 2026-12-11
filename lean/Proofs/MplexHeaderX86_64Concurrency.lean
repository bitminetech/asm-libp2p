import Proofs.MplexHeaderX86_64

namespace Libp2p.MplexHeader.X86_64

variable [placement : Placement]

open X86
open VarintPut.X86_64 (Observation RelatedPatch ReadEq StateEq applyStateWrites may_readN
  writeN_commute return_mem_change)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

omit placement in
private theorem locally_read_same {s : Cpu} {m : Mem} {a : Val} {b : BitVec 8}
    (memory : ReadEq m (s.mem.write a b)) (p : Val)
    (disjoint : ∀ j < 8, p + BitVec.ofNat 64 j ≠ a) :
    m.readSize .q p = s.mem.readSize .q p := by
  apply may_readN
  intro j hj
  rw [memory, Mem.read_write_ne _ _ _ _ (disjoint j hj)]

omit placement in
private theorem spill_state (s : Cpu) (running : s.ms = none) (r : GPR) (d : Val) (n : Nat) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := d}) (.reg r), n⟩ s =
    {s with mem := s.mem.writeSize .q (s.regs.rsp + d) (s.regs.get r), rip := s.rip + BitVec.ofNat 64 n} := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset,
    Regs.get, Value.trunc, Size.mask, full]

omit placement in
private theorem load_state (s : Cpu) (m : Mem) (running : s.ms = none) (r : GPR) (d : Val) (n : Nat)
    (read : m.readSize .q (s.regs.rsp + d) = s.mem.readSize .q (s.regs.rsp + d)) :
    let i : Instr := ⟨.mov .q (.reg r) (.mem {base := some .rsp, disp := d}), n⟩
    step i {s with mem := m} = {step i s with mem := m} := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
    Ea.addr, Ea.offset, Regs.get, Value.writeView, read]

omit placement in
private theorem branch_state (s : Cpu) (running : s.ms = none) (disp : Val) :
    step ⟨.call (.rel disp), 5⟩ s =
    if canonical (s.rip + 5#64 + disp) then
      { s with
        rip := s.rip + 5#64 + disp
        regs := {s.regs with rsp := s.regs.rsp - 8#64}
        mem := s.mem.writeSize .q (s.regs.rsp - 8#64) (s.rip + 5#64) }
    else s.halt (.unimplemented "non-canonical branch target (#GP(0) in hardware)") := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.push, Cpu.setReg, Cpu.writeMem,
    Cpu.setRip, Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask]

omit placement in
private theorem peer_spill {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (running : s.ms = none) (r : GPR) (d : Val) (n : Nat)
    (away : ∀ j < 8, a ≠ s.regs.rsp + d + BitVec.ofNat 64 j) :
    let i : Instr := ⟨.mov .q (.mem {base := some .rsp, disp := d}) (.reg r), n⟩
    RelatedPatch (step i s) (step i t) a b := by
  let mem := t.mem
  have clean : t = {s with mem} := related.1
  have bytes : ReadEq mem (s.mem.write a b) := related.2
  simp only
  rw [clean, spill_state s running, spill_state {s with mem} running]
  exact ⟨rfl, writeN_commute bytes _ _ _ away⟩

omit placement in
private theorem peer_reload {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (running : s.ms = none) (r : GPR) (d : Val) (n : Nat)
    (away : ∀ j < 8, s.regs.rsp + d + BitVec.ofNat 64 j ≠ a) :
    let i : Instr := ⟨.mov .q (.reg r) (.mem {base := some .rsp, disp := d}), n⟩
    RelatedPatch (step i s) (step i t) a b := by
  let mem := t.mem
  have clean : t = {s with mem} := related.1
  have bytes : ReadEq mem (s.mem.write a b) := related.2
  have same := locally_read_same bytes _ away
  simp only
  rw [clean, load_state s mem running r d n same]
  refine ⟨rfl, ?_⟩
  change ReadEq mem ((step ⟨.mov .q (.reg r) (.mem {base := some .rsp, disp := d}), n⟩ s).mem.write a b)
  rw [(reload s running r d n).2.1]
  exact bytes

omit placement in
private theorem peer_call {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (running : s.ms = none) (disp : Val)
    (away : ∀ j < 8, a ≠ s.regs.rsp - 8#64 + BitVec.ofNat 64 j) :
    RelatedPatch (step ⟨.call (.rel disp), 5⟩ s) (step ⟨.call (.rel disp), 5⟩ t) a b := by
  let mem := t.mem
  have clean : t = {s with mem} := related.1
  have bytes : ReadEq mem (s.mem.write a b) := related.2
  rw [clean, branch_state s running, branch_state {s with mem} running]
  change RelatedPatch (if canonical (s.rip + 5#64 + disp) then _ else _)
    (if canonical (s.rip + 5#64 + disp) then _ else _) a b
  split
  · exact ⟨rfl, writeN_commute bytes _ _ _ away⟩
  · simp only [RelatedPatch, Cpu.halt, running]
    exact ⟨True.intro, bytes⟩

omit placement in
private theorem peer_return {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (running : s.ms = none)
    (away : ∀ j < 8, s.regs.rsp + BitVec.ofNat 64 j ≠ a) :
    RelatedPatch (step ⟨.ret, 1⟩ s) (step ⟨.ret, 1⟩ t) a b := by
  let mem := t.mem
  have clean : t = {s with mem} := related.1
  have bytes : ReadEq mem (s.mem.write a b) := related.2
  rw [clean, return_mem_change s mem running (locally_read_same bytes _ away)]
  refine ⟨rfl, ?_⟩
  have unchanged : (step ⟨.ret, 1⟩ s).mem = s.mem := by
    simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.readMem, Cpu.setReg, Regs.get, Cpu.halt]
    split <;> rfl
  change ReadEq mem ((step ⟨.ret, 1⟩ s).mem.write a b)
  rw [unchanged]
  exact bytes

omit placement in
private theorem neutral_same (s : Cpu) (m : Mem) (running : s.ms = none)
    (g : GPR) (add : Bool) (value : Val) :
    let i : Instr := ⟨.bin (if add then .add else .sub) .q (.reg g) (.imm value), 4⟩
    step i {s with mem := m} = {step i s with mem := m} := by
  cases add <;>
    simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags]

omit placement in
private theorem peer_neutral {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (running : s.ms = none) (g : GPR) (add : Bool) (value : Val) :
    let i : Instr := ⟨.bin (if add then .add else .sub) .q (.reg g) (.imm value), 4⟩
    RelatedPatch (step i s) (step i t) a b := by
  let mem := t.mem
  have clean : t = {s with mem} := related.1
  have bytes : ReadEq mem (s.mem.write a b) := related.2
  simp only
  rw [clean, neutral_same s mem running g add value]
  refine ⟨rfl, ?_⟩
  have same := congrArg Cpu.mem (neutral_same s s.mem running g add value)
  simp only at same
  change ReadEq mem ((step _ s).mem.write a b)
  rw [same]
  exact bytes

def PeerSafe (e : Observation) (a : Val) : Prop :=
  (∀ p n, e.read = some (p, n) → ∀ j < n, p + BitVec.ofNat 64 j ≠ a) ∧
  (∀ p n, e.write = some (p, n) → ∀ j < n, a ≠ p + BitVec.ofNat 64 j)

theorem instruction_peer {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (running : s.ms = none)
    (i : Instr) (listed : i ∈ instructions) (away : PeerSafe (observe s i) a) :
    RelatedPatch (step i s) (step i t) a b := by
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact peer_neutral related running .rsp false 24
  · apply peer_spill related running
    apply away.2
    simp [observe, VarintPut.X86_64.observe, Ea.addr, Ea.offset, Regs.get]
  · apply peer_spill related running
    apply away.2
    simp [observe, VarintPut.X86_64.observe, Ea.addr, Ea.offset, Regs.get]
  · exact peer_call related running _ (away.2 _ _ rfl)
  · apply peer_reload related running
    apply away.1
    simp [observe, VarintPut.X86_64.observe, Ea.addr, Ea.offset, Regs.get]
  · apply peer_reload related running
    apply away.1
    simp [observe, VarintPut.X86_64.observe, Ea.addr, Ea.offset, Regs.get]
  · exact peer_neutral related running .rdi true 8
  · exact peer_neutral related running .rsi true 24
  · exact peer_call related running _ (away.2 _ _ rfl)
  · exact peer_neutral related running .rsp true 24
  · exact peer_return related running (away.1 _ _ rfl)

def CodeSafe (base a : Val) : Prop :=
  ¬Span base image.length a ∧ ¬Span (writer base) VarintPut.X86_64.image.length a

private theorem wrapper_fetch_patch {base : Val} {s t : Cpu} {a : Val} {b : BitVec 8}
    (rel : RelatedPatch s t a b) (outside : ¬Span base image.length a) :
    fetch base t = fetch base s := by
  have pc := congrArg Cpu.rip rel.1
  have bytes : memoryImage base t.mem = memoryImage base s.mem := by
    unfold memoryImage
    apply List.map_congr_left
    intro i member
    rw [rel.2, Mem.read_write_ne]
    intro addr
    exact outside ⟨i, List.mem_range.mp member, addr.symm⟩
  unfold fetch
  rw [pc, bytes]

inductive Step (base : Val) : Cpu → Observation → Cpu → Prop where
  | localStep {s after : Cpu} {i : Nat} :
      i < instructions.length → fetchedStep base i s after →
      Step base s (observe s instructions[i]!) after
  | writerStep {s : Cpu} {i : Instr} :
      s.ms = none → VarintPut.X86_64.fetch (writer base) s = some i →
      i ∈ VarintPut.X86_64.instructions →
      Step base s (VarintPut.X86_64.observe s i) (step i s)

omit placement in
private theorem same_observe (s : Cpu) (m : Mem) (i : Instr) :
    observe {s with mem := m} i = observe s i := by
  unfold observe
  split
  · rfl
  · exact VarintPut.X86_64.observe_mem s m i

theorem Step.patch {base : Val} {s after t : Cpu} {e : Observation} {a : Val} {b : BitVec 8}
    (cpu : Step base s e after) (rel : RelatedPatch s t a b)
    (code : CodeSafe base a) (away : PeerSafe e a) :
    ∃ next, Step base t e next ∧ RelatedPatch after next a b := by
  cases cpu with
  | @localStep result i listed retired =>
    obtain ⟨running, fetches, rfl⟩ := retired
    let inst := instructions[i]!
    have member : inst ∈ instructions := by
      rw [show inst = instructions[i]! from rfl, getElem!_pos instructions i listed]
      exact List.getElem_mem listed
    have live : t.ms = none := (congrArg Cpu.ms rel.1).trans running
    have fetched := (wrapper_fetch_patch rel code.1).trans fetches
    have observed : observe t inst = observe s inst :=
      (congrArg (fun v => observe v inst) rel.1).trans (same_observe s t.mem inst)
    have one : Step base t (observe t inst) (step inst t) :=
      .localStep listed ⟨live, fetched, rfl⟩
    exact ⟨_, observed ▸ one, instruction_peer rel running inst member away⟩
  | @writerStep inst running fetches member =>
    have live : t.ms = none := (congrArg Cpu.ms rel.1).trans running
    have fetched := (VarintPut.X86_64.fetch_peer rel
      (fun i hi hit => code.2 ⟨i, hi, hit.symm⟩)).trans fetches
    have observed : VarintPut.X86_64.observe t inst = VarintPut.X86_64.observe s inst :=
      (congrArg (fun v => VarintPut.X86_64.observe v inst) rel.1).trans
        (VarintPut.X86_64.observe_mem s t.mem inst)
    exact ⟨_, observed ▸ Step.writerStep live fetched member,
      VarintPut.X86_64.step_peer rel running inst member away.1 away.2⟩

inductive Retires (base : Val) : Cpu → List Observation → Cpu → Prop where
  | done (s : Cpu) : Retires base s [] s
  | cpu {s after final : Cpu} {e : Observation} {trace : List Observation} :
      Step base s e after → Retires base after trace final → Retires base s (e :: trace) final

theorem Retires.patch {base : Val} {s t u : Cpu} {events : List Observation} {a : Val} {b : BitVec 8}
    (run : Retires base s events t) (related : RelatedPatch s u a b)
    (code : CodeSafe base a) (safe : ∀ e ∈ events, PeerSafe e a) :
    ∃ final, Retires base u events final ∧ RelatedPatch t final a b := by
  induction run generalizing u with
  | done => exact ⟨u, .done _, related⟩
  | cpu step rest ih =>
    obtain ⟨next, edge, agree⟩ := step.patch related code (safe _ List.mem_cons_self)
    obtain ⟨final, later, result⟩ := ih agree (fun e mem => safe e (List.mem_cons_of_mem _ mem))
    exact ⟨final, .cpu edge later, result⟩

theorem Retires.patches {base : Val} {s t : Cpu} {events : List Observation}
    (run : Retires base s events t) (writes : List (Val × BitVec 8))
    (safe : ∀ w ∈ writes, CodeSafe base w.1 ∧ ∀ e ∈ events, PeerSafe e w.1) :
    ∃ final, Retires base (applyStateWrites s writes) events final ∧
      StateEq (applyStateWrites t writes) final := by
  induction writes generalizing s t with
  | nil => exact ⟨t, run, StateEq.refl _⟩
  | cons w rest ih =>
    obtain ⟨next, steps, same⟩ := run.patch (u := {s with mem := s.mem.write w.1 w.2})
      (a := w.1) (b := w.2) ⟨rfl, fun _ => rfl⟩ (safe w List.mem_cons_self).1 (safe w List.mem_cons_self).2
    obtain ⟨later, replay, replayEq⟩ := ih steps (fun k member => safe k (List.mem_cons_of_mem _ member))
    have middleEq : StateEq {t with mem := t.mem.write w.1 w.2} next := same
    exact ⟨later, replay, (middleEq.writes rest).trans replayEq⟩

/-- Each peer batch executes before its associated fetched CPU instruction. -/
inductive Interleaves (base : Val) : Cpu → List Observation → List (List (Val × BitVec 8)) → Cpu → Prop where
  | done (s : Cpu) : Interleaves base s [] [] s
  | cpu {s after final : Cpu} {event : Observation} {rest : List Observation}
      {before : List (Val × BitVec 8)} {slots : List (List (Val × BitVec 8))} :
      Step base (applyStateWrites s before) event after →
      Interleaves base after rest slots final →
      Interleaves base s (event :: rest) (before :: slots) final

theorem Retires.schedule {base : Val} {s t : Cpu} {events : List Observation}
    (run : Retires base s events t) (slots : List (List (Val × BitVec 8)))
    (length : slots.length = events.length)
    (allowed : ∀ w ∈ slots.flatten, CodeSafe base w.1 ∧ ∀ e ∈ events, PeerSafe e w.1) :
    ∃ final, Interleaves base s events slots final ∧ StateEq (applyStateWrites t slots.flatten) final := by
  induction events generalizing s t slots with
  | nil =>
    cases run
    cases slots with
    | nil => exact ⟨s, .done _, StateEq.refl _⟩
    | cons _ _ => simp at length
  | cons e tail ih =>
    cases slots with
    | nil => simp at length
    | cons writes rest =>
      have batch : ∀ w ∈ writes, CodeSafe base w.1 ∧ ∀ a ∈ e :: tail, PeerSafe a w.1 :=
        fun w mem => allowed w (by simp [mem])
      obtain ⟨patched, steps, patchedEq⟩ := run.patches writes batch
      cases steps with
      | cpu step later =>
        have tailLength : rest.length = tail.length := by simpa using length
        have peerTail : ∀ w ∈ rest.flatten, CodeSafe base w.1 ∧ ∀ a ∈ tail, PeerSafe a w.1 := by
          intro w mem
          have h := allowed w (by simp [mem])
          exact ⟨h.1, fun a aMem => h.2 a (List.mem_cons_of_mem _ aMem)⟩
        obtain ⟨final, sched, finalEq⟩ := ih later rest tailLength peerTail
        refine ⟨final, .cpu step sched, ?_⟩
        rw [List.flatten_cons, VarintPut.X86_64.applyStateWrites_append]
        exact (patchedEq.writes _).trans finalEq

theorem Retires.append {base : Val} {s t u : Cpu} {left right : List Observation}
    (a : Retires base s left t) (b : Retires base t right u) :
    Retires base s (left ++ right) u := by
  induction a with
  | done => exact b
  | cpu step _ ih => exact .cpu step (ih b)

private theorem retire_writer {base stop : Val} {s t : Cpu} {trace : List Observation}
    (run : VarintPut.X86_64.Replay (writer base) stop s trace t)
    (loaded : VarintPut.X86_64.ImageLoaded (writer base) s.mem)
    (separate : ∀ e ∈ trace, ∀ p n, e.write = some (p,n) →
      ∀ i < VarintPut.X86_64.image.length, ∀ j < n,
        writer base + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j) :
    Retires base s trace t := by
  induction run with
  | done _ _ => exact .done _
  | next running _ fetched later ih =>
    have known := VarintPut.X86_64.fetch_member loaded fetched
    have start := Step.writerStep (base := base) running fetched known
    have remains := VarintPut.X86_64.step_image _ _ _ loaded running known (separate _ List.mem_cons_self)
    exact .cpu start (ih remains (fun e mem => separate e (List.mem_cons_of_mem _ mem)))

private theorem writer_footprint {base : Val} {s : Cpu} (entry : VarintPut.X86_64.Entry (writer base) s) :
    ∀ e ∈ VarintPut.X86_64.callTrace (writer base) s,
      VarintPut.X86_64.Within (VarintPut.X86_64.CallRead s) (Span s.regs.rsi 24) e := by
  obtain ⟨_, _, footprint, _⟩ := VarintPut.X86_64.equal.memorySafety _ _ entry
  exact footprint

theorem retire_call {base : Val} {s t : Cpu} (entry : VarintPut.X86_64.Entry (writer base) s)
    (run : VarintPut.X86_64.Run (writer base) s t) :
    Retires base s (VarintPut.X86_64.callTrace (writer base) s) t := by
  apply retire_writer run entry.loaded
  intro e mem p n h i hi j hj
  obtain ⟨k, hk, address⟩ := (writer_footprint entry e mem).2 p n h j hj
  rw [address]
  exact entry.codeSeparate i hi k hk

def wrapperPrologueTrace (base stack : Val) : List Observation :=
  [⟨base, 4, none, none⟩, ⟨base + 4#64, 4, none, some (stack + 8#64, 8)⟩,
   ⟨base + 8#64, 5, none, some (stack + 16#64, 8)⟩, ⟨base + 13#64, 5, none, some (stack, 8)⟩]

def wrapperMiddleTrace (base stack : Val) : List Observation :=
  [⟨base + 18#64, 4, some (stack + 8#64, 8), none⟩,
   ⟨base + 22#64, 5, some (stack + 16#64, 8), none⟩, ⟨base + 27#64, 4, none, none⟩,
   ⟨base + 31#64, 4, none, none⟩, ⟨base + 35#64, 5, none, some (stack, 8)⟩]

def wrapperEpilogueTrace (base stack : Val) : List Observation :=
  [⟨base + 40#64, 4, none, none⟩, ⟨base + 44#64, 1, some (stack + 32#64, 8), none⟩]

theorem retire_prologue (base : Val) (s : Cpu) (entry : Entry base s) (edges : PrologueFetched base s) :
    Retires base s (wrapperPrologueTrace base (privateStack s)) (firstCall s) := by
  obtain ⟨a, b, c, t0, t1, t2, t3⟩ := edges
  have h0 := sub_stack s t0.1
  have h1 := spill_input a t1.1
  have h2 := spill_output b t2.1
  have pa : a.rip = base + 4#64 := by rw [t0.2.2, h0.2.2.1, entry.pc]
  have pb : b.rip = base + 8#64 := by rw [t1.2.2, h1.2.2.1, pa, BitVec.add_assoc]; rfl
  have pc : c.rip = base + 13#64 := by rw [t2.2.2, h2.2.2.1, pb, BitVec.add_assoc]; rfl
  have atA : a.regs.rsp = privateStack s + 8#64 := by
    rw [t0.2.2, h0.1]
    change s.regs.rsp - 24#64 = _
    simp [privateStack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have atB : b.regs.rsp = privateStack s + 8#64 := by rw [t1.2.2, h1.2.1, atA]
  have atC : c.regs.rsp = privateStack s + 8#64 := by rw [t2.2.2, h2.2.1, atB]
  have first : observe s instructions[0]! = ⟨base, 4, none, none⟩ := by
    change (⟨s.rip, 4, none, none⟩ : Observation) = _
    rw [entry.pc]
  have second : observe a instructions[1]! = ⟨base + 4#64, 4, none, some (privateStack s + 8#64, 8)⟩ := by
    simp [observe, instructions, VarintPut.X86_64.observe, Ea.addr, Ea.offset, Regs.get, Size.bytes, pa, atA]
  have third : observe b instructions[2]! = ⟨base + 8#64, 5, none, some (privateStack s + 16#64, 8)⟩ := by
    simp [observe, instructions, VarintPut.X86_64.observe, Ea.addr, Ea.offset, Regs.get, Size.bytes, pb, atB, BitVec.add_assoc]
  have fourth : observe c instructions[3]! = ⟨base + 13#64, 5, none, some (privateStack s, 8)⟩ := by
    change (⟨c.rip, 5, none, some (c.regs.rsp - 8#64, 8)⟩ : Observation) = _
    rw [pc, atC, BitVec.add_sub_cancel]
  unfold wrapperPrologueTrace
  rw [← first, ← second, ← third, ← fourth]
  exact .cpu (.localStep (by change _ < 11; decide) t0) (.cpu (.localStep (by change _ < 11; decide) t1)
    (.cpu (.localStep (by change _ < 11; decide) t2) (.cpu (.localStep (by change _ < 11; decide) t3) (.done _))))

theorem retire_middle (base stack : Val) (s : Cpu) (edges : CallsFetched base s)
    (pc : s.rip = base + 18#64) (atSP : s.regs.rsp = stack + 8#64) :
    Retires base s (wrapperMiddleTrace base stack) (secondCall s) := by
  obtain ⟨a, b, c, d, t4, t5, t6, t7, t8⟩ := edges
  have h4 := reload_input s t4.1
  have h5 := reload_output a t5.1
  have h6 := advance_input b t6.1
  have h7 := advance_output c t7.1
  have pa : a.rip = base + 22#64 := by rw [t4.2.2, h4.2.2.1, pc, BitVec.add_assoc]; rfl
  have pb : b.rip = base + 27#64 := by rw [t5.2.2, h5.2.2.1, pa, BitVec.add_assoc]; rfl
  have pC : c.rip = base + 31#64 := by rw [t6.2.2, h6.2.2.1, pb, BitVec.add_assoc]; rfl
  have pd : d.rip = base + 35#64 := by rw [t7.2.2, h7.2.2.1, pC, BitVec.add_assoc]; rfl
  have asp : a.regs.rsp = stack + 8#64 := by rw [t4.2.2, h4.1]; exact atSP
  have bsp : b.regs.rsp = stack + 8#64 := by rw [t5.2.2, h5.1]; exact asp
  have csp : c.regs.rsp = stack + 8#64 := by rw [t6.2.2, h6.1]; exact bsp
  have dsp : d.regs.rsp = stack + 8#64 := by rw [t7.2.2, h7.1]; exact csp
  have first : observe s instructions[4]! = ⟨base + 18#64, 4, some (stack + 8#64, 8), none⟩ := by
    simp [observe, instructions, VarintPut.X86_64.observe, Ea.addr, Ea.offset, Regs.get, Size.bytes, pc, atSP]
  have second : observe a instructions[5]! = ⟨base + 22#64, 5, some (stack + 16#64, 8), none⟩ := by
    simp [observe, instructions, VarintPut.X86_64.observe, Ea.addr, Ea.offset, Regs.get, Size.bytes, pa, asp, BitVec.add_assoc]
  have third : observe b instructions[6]! = ⟨base + 27#64, 4, none, none⟩ := by
    change (⟨b.rip, 4, none, none⟩ : Observation) = _
    rw [pb]
  have fourth : observe c instructions[7]! = ⟨base + 31#64, 4, none, none⟩ := by
    change (⟨c.rip, 4, none, none⟩ : Observation) = _
    rw [pC]
  have fifth : observe d instructions[8]! = ⟨base + 35#64, 5, none, some (stack, 8)⟩ := by
    change (⟨d.rip, 5, none, some (d.regs.rsp - 8#64, 8)⟩ : Observation) = _
    rw [pd, dsp, BitVec.add_sub_cancel]
  unfold wrapperMiddleTrace
  rw [← first, ← second, ← third, ← fourth, ← fifth]
  exact .cpu (.localStep (by change _ < 11; decide) t4) (.cpu (.localStep (by change _ < 11; decide) t5)
    (.cpu (.localStep (by change _ < 11; decide) t6) (.cpu (.localStep (by change _ < 11; decide) t7) (.cpu (.localStep (by change _ < 11; decide) t8) (.done _)))))

theorem retire_epilogue (base stack : Val) (s : Cpu) (edges : EpilogueFetched base s)
    (pc : s.rip = base + 40#64) (atSP : s.regs.rsp = stack + 8#64) :
    Retires base s (wrapperEpilogueTrace base stack) (epilogue s) := by
  obtain ⟨a, t9, t10⟩ := edges
  have h9 := add_effect s t9.1 .rsp 24
  have pa : a.rip = base + 44#64 := by
    rw [t9.2.2]
    change (step ⟨.bin .add .q (.reg .rsp) (.imm 24), 4⟩ s).rip = _
    rw [h9.2.2.1, pc, BitVec.add_assoc]
    rfl
  have asp : a.regs.rsp = stack + 32#64 := by
    rw [t9.2.2]
    change (step ⟨.bin .add .q (.reg .rsp) (.imm 24), 4⟩ s).regs.rsp = _
    rw [h9.1]
    change s.regs.rsp + 24#64 = _
    rw [atSP, BitVec.add_assoc]
    rfl
  have first : observe s instructions[9]! = ⟨base + 40#64, 4, none, none⟩ := by
    change (⟨s.rip, 4, none, none⟩ : Observation) = _
    rw [pc]
  have second : observe a instructions[10]! = ⟨base + 44#64, 1, some (stack + 32#64, 8), none⟩ := by
    change (⟨a.rip, 1, some (a.regs.rsp, 8), none⟩ : Observation) = _
    rw [pa, asp]
  unfold wrapperEpilogueTrace
  rw [← first, ← second]
  exact .cpu (.localStep (by change _ < 11; decide) t9) (.cpu (.localStep (by change _ < 11; decide) t10) (.done _))

def publicWriter (base input out stack value : Val) : List Observation :=
  VarintPut.X86_64.setupTrace base input out ++
    VarintPut.X86_64.loopTrace base out stack 9 (out + 8#64) value

def publicTrace (base : Val) (s : Cpu) : List Observation :=
  wrapperPrologueTrace base (privateStack s) ++
  publicWriter (writer base) s.regs.rdi s.regs.rsi (privateStack s) (s.mem.readSize .q s.regs.rdi) ++
  wrapperMiddleTrace base (privateStack s) ++
  publicWriter (writer base) (s.regs.rdi + 8#64) (s.regs.rsi + 24#64)
      (privateStack s) (s.mem.readSize .q (s.regs.rdi + 8#64)) ++
  wrapperEpilogueTrace base (privateStack s)

def MayRead (s : Cpu) (a : Val) : Prop :=
  Span s.regs.rdi 16 a ∨ Span (privateStack s) 40 a

def MayWrite (s : Cpu) (a : Val) : Prop :=
  Span s.regs.rsi 48 a ∨ Span (privateStack s) 32 a

omit placement in
private theorem wrapper_within (s : Cpu) (base : Val) (e : Observation)
    (seen : e ∈ wrapperPrologueTrace base (privateStack s) ++ wrapperMiddleTrace base (privateStack s) ++
      wrapperEpilogueTrace base (privateStack s)) :
    VarintPut.X86_64.Within (MayRead s) (MayWrite s) e := by
  have read0 : ∀ p n, e.read = some (p,n) → ∀ j < n, Span (privateStack s) 40 (p + BitVec.ofNat 64 j) := by
    intro p n h j hj
    simp only [wrapperPrologueTrace, wrapperMiddleTrace, wrapperEpilogueTrace, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with ((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl)) | (rfl | rfl) <;>
      simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
    all_goals obtain ⟨rfl, rfl⟩ := h
    · exact subspan (offset := 8) (by decide) ⟨j, hj, rfl⟩
    · exact subspan (offset := 16) (by decide) ⟨j, hj, rfl⟩
    · exact subspan (offset := 32) (by decide) ⟨j, hj, rfl⟩
  have write0 : ∀ p n, e.write = some (p,n) → ∀ j < n, Span (privateStack s) 32 (p + BitVec.ofNat 64 j) := by
    intro p n h j hj
    simp only [wrapperPrologueTrace, wrapperMiddleTrace, wrapperEpilogueTrace, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with ((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl)) | (rfl | rfl) <;>
      simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
    all_goals obtain ⟨rfl, rfl⟩ := h
    · exact subspan (offset := 8) (by decide) ⟨j, hj, rfl⟩
    · exact subspan (offset := 16) (by decide) ⟨j, hj, rfl⟩
    · exact ⟨j, by omega, rfl⟩
    · exact ⟨j, by omega, rfl⟩
  exact ⟨fun p n h j hj => .inr (read0 p n h j hj), fun p n h j hj => .inr (write0 p n h j hj)⟩

private theorem writer_within {base : Val} {s c : Cpu} {offsetIn offsetOut : Nat}
    (entry : VarintPut.X86_64.Entry (writer base) c)
    (inAt : c.regs.rdi = s.regs.rdi + BitVec.ofNat 64 offsetIn)
    (outAt : c.regs.rsi = s.regs.rsi + BitVec.ofNat 64 offsetOut)
    (atSP : c.regs.rsp = privateStack s)
    (inFit : offsetIn + 8 ≤ 16) (outFit : offsetOut + 24 ≤ 48)
    (e : Observation) (inTrace : e ∈ VarintPut.X86_64.callTrace (writer base) c) :
    VarintPut.X86_64.Within (MayRead s) (MayWrite s) e := by
  obtain ⟨read, write⟩ := writer_footprint entry e inTrace
  constructor
  · intro p n h j hj
    rcases read p n h j hj with src | ret
    · rw [inAt] at src
      exact .inl (subspan inFit src)
    · rw [atSP] at ret
      obtain ⟨k, hk, address⟩ := ret
      exact .inr ⟨k, by omega, address⟩
  · intro p n h j hj
    have out := write p n h j hj
    rw [outAt] at out
    exact .inl (subspan outFit out)

def RecordMatches (m : Mem) (address value : Val) : Prop :=
  let bytes := (Libp2p.VarintPut.reference (UInt64.ofBitVec value)).map UInt8.toBitVec
  (∀ i, i < 8 → m.read (address + BitVec.ofNat 64 i) =
    ((BitVec.ofNat 64 bytes.length) >>> (8 * i)).setWidth 8) ∧
  (∀ i, i < 16 → m.read (address + 8#64 + BitVec.ofNat 64 i) = bytes[i]?.getD 0)

omit placement in
private theorem record_of_writer (s : Cpu) (m : Mem) (result value : Val)
    (pointer : s.regs.rsi = result) (read : s.mem.readSize .q s.regs.rdi = value)
    (output : VarintPut.X86_64.Output s m) : RecordMatches m result value := by
  unfold RecordMatches
  unfold VarintPut.X86_64.Output VarintPut.X86_64.payloadByte VarintPut.X86_64.bytes VarintPut.X86_64.value at output
  rw [pointer, read] at output
  exact output

structure Result (s final : Cpu) : Prop where
  status : final.regs.rax = 0
  running : final.ms = none
  stack : final.regs.rsp = s.regs.rsp + 8#64
  ret : final.rip = s.mem.readSize .q s.regs.rsp
  preserved : privateAbi final.regs = privateAbi s.regs
  ambient : VarintPut.X86_64.ambient final = VarintPut.X86_64.ambient s
  first : RecordMatches final.mem s.regs.rsi (s.mem.readSize .q s.regs.rdi)
  second : RecordMatches final.mem (s.regs.rsi + 24#64) (s.mem.readSize .q (s.regs.rdi + 8#64))
  frame : ∀ a, ¬MayWrite s a → final.mem.read a = s.mem.read a

theorem public_execution (base : Val) (s : Cpu) (entry : Entry base s) :
    ∃ final, Retires base s (publicTrace base s) final ∧ Result s final ∧
      (publicTrace base s).length ≤ 181 ∧
      ∀ e ∈ publicTrace base s, VarintPut.X86_64.Within (MayRead s) (MayWrite s) e := by
  obtain ⟨f1, f2, final, run1, run2, start, middle, ending, rfl, pc, sp, status, first, second, frame,
    v1, v2, effects, abi, pc1, pc2, sp1, sp2, in1, out1, stk1, in2, out2, stk2, e2, limit, live⟩ :=
    serial_execution base s entry
  let e1 := first_call_entry base s entry
  have trace1 : VarintPut.X86_64.callTrace (writer base) (firstCall s) =
      publicWriter (writer base) s.regs.rdi s.regs.rsi (privateStack s) (s.mem.readSize .q s.regs.rdi) := by
    unfold VarintPut.X86_64.callTrace publicWriter
    rw [v1, in1, out1, stk1]
  have trace2 : VarintPut.X86_64.callTrace (writer base) (secondCall f1) =
      publicWriter (writer base) (s.regs.rdi + 8#64) (s.regs.rsi + 24#64)
        (privateStack s) (s.mem.readSize .q (s.regs.rdi + 8#64)) := by
    unfold VarintPut.X86_64.callTrace publicWriter
    rw [v2, in2, out2, stk2]
  have replay := ((((retire_prologue base s entry start).append (retire_call e1 run1)).append
    (retire_middle base (privateStack s) f1 middle pc1 sp1)).append (retire_call e2 run2)).append
      (retire_epilogue base (privateStack s) f2 ending pc2 sp2)
  refine ⟨_, ?_, ⟨status, live, sp, pc, abi, effects, record_of_writer _ _ _ _ out1 v1 first,
    record_of_writer _ _ _ _ out2 v2 second, fun a away =>
      frame a (fun h => away (.inr h)) (fun h => away (.inl h))⟩, ?_, ?_⟩
  · unfold publicTrace
    rw [← trace1, ← trace2]
    exact replay
  · unfold publicTrace
    rw [← trace1, ← trace2]
    simp only [List.length_append]
    change 4 + _ + 5 + _ + 2 ≤ 181
    omega
  · intro evt seen
    unfold publicTrace at seen
    rw [← trace1, ← trace2] at seen
    simp only [List.mem_append] at seen
    rcases seen with ((((h | h) | h) | h) | h)
    · exact wrapper_within s base evt (by simp [h])
    · exact writer_within e1 (offsetIn := 0) (offsetOut := 0)
        (by simpa only [BitVec.add_zero] using in1) (by simpa only [BitVec.add_zero] using out1)
        stk1 (by decide) (by decide) evt h
    · exact wrapper_within s base evt (by simp [h])
    · exact writer_within e2 (offsetIn := 8) (offsetOut := 24) in2 out2 stk2 (by decide) (by decide) evt h
    · exact wrapper_within s base evt (by simp [h])

def PeerLoan (base : Val) (s : Cpu) (a : Val) : Prop :=
  CodeSafe base a ∧ ¬MayRead s a ∧ ¬MayWrite s a

omit placement in
private theorem writes_cpu (s : Cpu) (writes : List (Val × BitVec 8)) :
    applyStateWrites s writes = {s with mem := (applyStateWrites s writes).mem} := by
  induction writes generalizing s with
  | nil => rfl
  | cons w tail ih => exact ih {s with mem := s.mem.write w.1 w.2}

omit placement in
private theorem writes_unchanged (s : Cpu) (writes : List (Val × BitVec 8)) (a : Val)
    (apart : ∀ w ∈ writes, w.1 ≠ a) :
    (applyStateWrites s writes).mem.read a = s.mem.read a := by
  induction writes generalizing s with
  | nil => rfl
  | cons w tail ih =>
    change (applyStateWrites {s with mem := s.mem.write w.1 w.2} tail).mem.read a = s.mem.read a
    rw [ih _ (fun k member => apart k (List.mem_cons_of_mem _ member))]
    exact Mem.read_write_ne _ _ _ _ (apart w List.mem_cons_self).symm

omit placement in
private theorem writes_same (s t : Cpu) (writes : List (Val × BitVec 8)) (a : Val)
    (same : s.mem.read a = t.mem.read a) :
    (applyStateWrites s writes).mem.read a = (applyStateWrites t writes).mem.read a := by
  induction writes generalizing s t with
  | nil => exact same
  | cons w tail ih =>
    apply ih
    change (s.mem.write w.1 w.2).read a = (t.mem.write w.1 w.2).read a
    by_cases equal : a = w.1
    · subst a
      simp
    · simpa only [Mem.read_write_ne _ _ _ _ equal] using same

omit placement in
private theorem preserve_record {m n : Mem} {base value : Val}
    (result : RecordMatches m base value) (same : ∀ a, Span base 24 a → n.read a = m.read a) :
    RecordMatches n base value := by
  constructor
  · intro i hi
    exact (same _ ⟨i, by omega, rfl⟩).trans (result.1 i hi)
  · intro i hi
    have equal := same (base + 8#64 + BitVec.ofNat 64 i) ⟨8 + i, by omega,
      by simp [BitVec.ofNat_add, BitVec.add_assoc]⟩
    exact equal.trans (result.2 i hi)

theorem scheduled_execution (base : Val) (s : Cpu) (entry : Entry base s)
    (slots : List (List (Val × BitVec 8))) (length : slots.length = (publicTrace base s).length)
    (loans : ∀ w ∈ slots.flatten, PeerLoan base s w.1) :
    ∃ final, Interleaves base s (publicTrace base s) slots final ∧
      final.regs.rax = 0 ∧ final.ms = none ∧ final.regs.rsp = s.regs.rsp + 8#64 ∧ final.rip = s.mem.readSize .q s.regs.rsp ∧
      privateAbi final.regs = privateAbi s.regs ∧ VarintPut.X86_64.ambient final = VarintPut.X86_64.ambient s ∧
      RecordMatches final.mem s.regs.rsi (s.mem.readSize .q s.regs.rdi) ∧
      RecordMatches final.mem (s.regs.rsi + 24#64) (s.mem.readSize .q (s.regs.rdi + 8#64)) ∧
      ∀ a, ¬MayWrite s a → final.mem.read a = (applyStateWrites s slots.flatten).mem.read a := by
  obtain ⟨serial, run, result, _, footprint⟩ := public_execution base s entry
  have safe : ∀ w ∈ slots.flatten, CodeSafe base w.1 ∧ ∀ e ∈ publicTrace base s, PeerSafe e w.1 := by
    intro w h
    obtain ⟨code, read, write⟩ := loans w h
    refine ⟨code, fun e seen => ⟨?_, ?_⟩⟩
    · intro p n present j hj equal
      exact read (equal ▸ (footprint e seen).1 p n present j hj)
    · intro p n present j hj equal
      exact write (equal.symm ▸ (footprint e seen).2 p n present j hj)
  obtain ⟨final, scheduled, same⟩ := run.schedule slots length safe
  have finalCPU : final = {serial with mem := final.mem} :=
    same.1.trans (congrArg (fun cpu : Cpu => { cpu with mem := final.mem })
      (writes_cpu serial slots.flatten))
  have finalRead (a : Val) (within : MayWrite s a) : final.mem.read a = serial.mem.read a :=
    (same.2 a).trans (writes_unchanged serial slots.flatten a (fun w member hit =>
      (loans w member).2.2 (hit.symm ▸ within)))
  have first : RecordMatches final.mem s.regs.rsi (s.mem.readSize .q s.regs.rdi) :=
    preserve_record result.first (fun a ⟨i, hi, eq⟩ => finalRead a (.inl ⟨i, by omega, eq⟩))
  have second : RecordMatches final.mem (s.regs.rsi + 24#64) (s.mem.readSize .q (s.regs.rdi + 8#64)) :=
    preserve_record result.second (fun a inside => finalRead a (.inl (subspan (offset := 24) (by decide) inside)))
  refine ⟨final, scheduled, ?_, ?_, ?_, ?_, ?_, ?_, first, second, ?_⟩
  · rw [finalCPU]; exact result.status
  · rw [finalCPU]; exact result.running
  · rw [finalCPU]; exact result.stack
  · rw [finalCPU]; exact result.ret
  · rw [finalCPU]; exact result.preserved
  · rw [finalCPU]; exact result.ambient
  · intro a outside
    exact (same.2 a).trans (writes_same serial s slots.flatten a (result.frame a outside))

omit placement in
private theorem fetch_in_span {base : Val} {s : Cpu} (addrs : List Nat) (width : Nat)
    (offsetsWithin : ∀ n ∈ addrs, n < width) (code : Option Instr)
    (fetches : (if (s.rip - base).toNat ∈ addrs then code else none) = some inst) :
    Span base width s.rip := by
  split at fetches
  · rename_i member
    refine ⟨(s.rip - base).toNat, offsetsWithin _ member, ?_⟩
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  · contradiction

omit placement in
private theorem observed_pc (s : Cpu) (i : Instr) :
    (VarintPut.X86_64.observe s i).pc = s.rip := by
  unfold VarintPut.X86_64.observe
  split <;> rfl

theorem Step.code {base : Val} {s t : Cpu} {e : Observation} (edge : Step base s e t) :
    ¬ CodeSafe base e.pc := by
  cases edge with
  | @localStep _ i inside fetched =>
    have code : Span base image.length s.rip := by
      apply fetch_in_span offsets image.length (by change ∀ n ∈ offsets, n < 45; decide +kernel) _ fetched.2.1
    have pc : (observe s instructions[i]!).pc = s.rip := by
      unfold observe
      split
      · rfl
      · exact observed_pc _ _
    intro safe
    exact safe.1 (pc.symm ▸ code)
  | writerStep ready fetched inside =>
    have code : Span (writer base) VarintPut.X86_64.image.length s.rip := by
      apply fetch_in_span VarintPut.X86_64.offsets _ (by decide +kernel) _ fetched
    intro safe
    exact safe.2 ((observed_pc _ _).symm ▸ code)

theorem Retires.code {base : Val} {s t : Cpu} {events : List Observation}
    (run : Retires base s events t) : ∀ e ∈ events, ¬CodeSafe base e.pc := by
  induction run with
  | done _ => simp
  | cpu edge rest ih =>
    intro e member
    rcases List.mem_cons.mp member with rfl | tail
    · exact edge.code
    · exact ih e tail

theorem public_trace_equal (base : Val) (s t : Cpu)
    (inPtr : s.regs.rdi = t.regs.rdi) (outPtr : s.regs.rsi = t.regs.rsi)
    (sp : s.regs.rsp = t.regs.rsp)
    (key : s.mem.readSize .q s.regs.rdi = t.mem.readSize .q t.regs.rdi)
    (size : s.mem.readSize .q (s.regs.rdi + 8#64) = t.mem.readSize .q (t.regs.rdi + 8#64)) :
    publicTrace base s = publicTrace base t := by
  unfold publicTrace
  rw [key, size, inPtr, outPtr, show privateStack s = privateStack t by unfold privateStack; rw [sp]]

end Libp2p.MplexHeader.X86_64
