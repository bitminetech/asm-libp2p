import Proofs.VarintLengthX86_64

namespace Libp2p.VarintLength.X86_64
open X86
set_option linter.unusedSimpArgs false

/-- Bytewise memory equivalence and disjoint write commutation adapted from
asm-discv5 Discv5ENREndpointX86_64Concurrency. -/

theorem readEq_patch {m m' : Mem} (same : ReadEq m m') (a : Val) (b : BitVec 8) :
    ReadEq (m.write a b) (m'.write a b) := by
  intro p
  by_cases eq : p = a
  · subst p
    simp
  · simpa only [Mem.read_write_ne _ _ _ _ eq] using same p

theorem write_commute (m : Mem) (a p : Val) (b v : BitVec 8) (apart : a ≠ p) :
    ReadEq ((m.write a b).write p v) ((m.write p v).write a b) := by
  intro q
  by_cases left : q = a
  · subst q
    simp [apart]
  · by_cases right : q = p
    · subst q
      simp [apart.symm]
    · simp [left, right]

theorem writeN_commute {m m' : Mem} {a : Val} {b : BitVec 8}
    (same : ReadEq m' (m.write a b)) (p v : Val) (n : Nat)
    (away : ∀ i < n, a ≠ p + BitVec.ofNat 64 i) :
    ReadEq (m'.writeN p v n) ((m.writeN p v n).write a b) := by
  induction n generalizing m m' p v with
  | zero => exact same
  | succ n ih =>
    have head : a ≠ p := by simpa using away 0 (by omega)
    have tail (i : Nat) (inside : i < n) : a ≠ p + 1#64 + BitVec.ofNat 64 i := by
      rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact away (1+i) (by omega)
    let w := v.setWidth 8
    have edge : ReadEq (m'.write p w) ((m.write p w).write a b) :=
      fun q => (readEq_patch same p w q).trans (write_commute m a p b w head q)
    exact ih edge _ _ tail


/-- A peer state differs only by one disjoint byte store, up to memory reads. -/
def RelatedPatch (original patched : Cpu) (a : Val) (b : BitVec 8) : Prop :=
  patched = {original with mem := patched.mem} ∧ ReadEq patched.mem (original.mem.write a b)

theorem may_readN {m m' : Mem} (p : Val) (n : Nat)
    (same : ∀ i, i < n → m.read (p + BitVec.ofNat 64 i) = m'.read (p + BitVec.ofNat 64 i)) :
    m.readN p n = m'.readN p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have front : m.read p = m'.read p := by simpa using same 0 (by omega)
    have rest (i : Nat) (inside : i < n) :
        m.read (p + 1#64 + BitVec.ofNat 64 i) = m'.read (p + 1#64 + BitVec.ofNat 64 i) := by
      rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact same (1 + i) (by omega)
    simp only [Mem.readN, front]
    exact congrArg (fun v : Val => (v <<< 8) ||| (m'.read p).setWidth 64) (ih _ rest)

theorem observe_mem (s : Cpu) (m : Mem) (i : Instr) :
    observe {s with mem := m} i = observe s i := by
  unfold observe
  split <;> rfl

theorem load_mem_change (s : Cpu) (m : Mem) (running : s.ms = none)
    (input : m.readSize .q s.regs.rdi = s.mem.readSize .q s.regs.rdi) :
    step ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi}), 3⟩ {s with mem := m} =
      {step ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi}), 3⟩ s with mem := m} := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.readMem, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set, Ea.addr, Ea.offset,
    Value.writeView, input]

theorem store_state (s : Cpu) (running : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsi}) (.reg .rax), 3⟩ s =
      {s with mem := s.mem.writeSize .q s.regs.rsi s.regs.rax, rip := s.rip + 3#64} := by
  have full (v : BitVec 64) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Regs.get, Ea.addr, Ea.offset,
    Value.trunc, Size.mask, full]

theorem return_mem_change (s : Cpu) (m : Mem) (running : s.ms = none)
    (stack : m.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp) :
    step ⟨.ret, 1⟩ {s with mem := m} = {step ⟨.ret, 1⟩ s with mem := m} := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.readMem, Cpu.setReg, Regs.get,
    Cpu.halt, stack]
  split <;> rfl

theorem neutral_mem (s : Cpu) (m : Mem) (inst : Instr) (running : s.ms = none)
    (leaf : inst ∈ instructions) (neutral : (observe s inst).read = none ∧ (observe s inst).write = none) :
    step inst {s with mem := m} = {step inst s with mem := m} := by
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at leaf
  rcases leaf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try simp [observe] at neutral
  all_goals simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
    Cpu.setRipChecked, Cpu.halt, Ea.offset]
  all_goals split <;> simp_all
  all_goals split <;> rfl

/-- Each listed instruction commutes with a peer write outside its data footprint. -/
theorem step_peer {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (running : s.ms = none)
    (inst : Instr) (leaf : inst ∈ instructions)
    (noRead : ∀ addr count, (observe s inst).read = some (addr, count) →
      ∀ j, j < count → addr + BitVec.ofNat 64 j ≠ a)
    (noWrite : ∀ addr count, (observe s inst).write = some (addr, count) →
      ∀ j, j < count → a ≠ addr + BitVec.ofNat 64 j) :
    RelatedPatch (step inst s) (step inst t) a b := by
  let m := t.mem
  have clean : t = {s with mem := m} := related.1
  have memory : ReadEq m (s.mem.write a b) := related.2
  rw [clean]
  by_cases load : inst = ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi}), 3⟩
  · subst inst
    have input : m.readSize .q s.regs.rdi = s.mem.readSize .q s.regs.rdi := by
      apply may_readN
      intro j bound
      have obs : (observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi}), 3⟩).read = some (s.regs.rdi, 8) := by
        simp [observe, Ea.addr, Ea.offset, Regs.get]
      rw [memory, Mem.read_write_ne _ _ _ _ (noRead _ _ obs j bound)]
    rw [load_mem_change s m running input]
    have same := load_effect s running
    exact ⟨rfl, by change ReadEq m ((step ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi}), 3⟩ s).mem.write a b); rw [same.2.2.1]; exact memory⟩
  by_cases ret : inst = ⟨.ret, 1⟩
  · subst inst
    have slot : m.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
      apply may_readN
      intro j bound
      rw [memory, Mem.read_write_ne _ _ _ _ (noRead _ _ rfl j bound)]
    rw [return_mem_change s m running slot]
    have same : (step ⟨.ret, 1⟩ s).mem = s.mem := by
      simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.readMem, Cpu.setReg, Regs.get, Cpu.halt]
      split <;> rfl
    exact ⟨rfl, by change ReadEq m ((step ⟨.ret, 1⟩ s).mem.write a b); rw [same]; exact memory⟩
  by_cases store : inst = ⟨.mov .q (.mem {base := some .rsi}) (.reg .rax), 3⟩
  · subst inst
    rw [store_state s running, store_state {s with mem := m} running]
    have obs : (observe s ⟨.mov .q (.mem {base := some .rsi}) (.reg .rax), 3⟩).write = some (s.regs.rsi, 8) := by
      simp [observe, Ea.addr, Ea.offset, Regs.get]
    exact ⟨rfl, writeN_commute memory _ _ _ (noWrite _ _ obs)⟩
  have neutral : (observe s inst).read = none ∧ (observe s inst).write = none := by
    simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at leaf
    rcases leaf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | contradiction
    | exact ⟨rfl, rfl⟩
  rw [neutral_mem s m inst running leaf neutral]
  have sameMem : (step inst s).mem = s.mem := by
    have h := congrArg Cpu.mem (neutral_mem s s.mem inst running leaf neutral)
    exact h
  exact ⟨rfl, by change ReadEq m ((step inst s).mem.write a b); rw [sameMem]; exact memory⟩

/-- A fetched instruction from the pinned image is one of the ten listed sites. -/
theorem fetch_member {base : Val} {s : Cpu} {inst : Instr}
    (loaded : ImageLoaded base s.mem) (fetched : fetch base s = some inst) : inst ∈ instructions := by
  dsimp only [fetch] at fetched
  split at fetched
  case isTrue inside =>
    rw [loaded] at fetched
    have member : some inst ∈ offsets.map (fun i => decode (image.drop i)) :=
      List.mem_map.mpr ⟨_, inside, fetched⟩
    rw [image_decode] at member
    obtain ⟨original, listed, same⟩ := List.mem_map.mp member
    exact Option.some.inj same ▸ listed
  case isFalse => contradiction

/-- Only the store instruction can change memory. -/
theorem nonstore_mem (s : Cpu) (inst : Instr) (running : s.ms = none)
    (leaf : inst ∈ instructions)
    (notStore : inst ≠ ⟨.mov .q (.mem {base := some .rsi}) (.reg .rax), 3⟩) :
    (step inst s).mem = s.mem := by
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at leaf
  rcases leaf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try contradiction
  all_goals simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.readMem, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
    Cpu.setRipChecked, Cpu.halt, Ea.addr, Ea.offset, Regs.get, Regs.set]
  all_goals split <;> simp_all
  all_goals split <;> rfl

/-- Disjointness of the observed write keeps the entire candidate image resident. -/
theorem step_image (base : Val) (s : Cpu) (inst : Instr) (loaded : ImageLoaded base s.mem)
    (running : s.ms = none) (leaf : inst ∈ instructions)
    (apart : ∀ p n, (observe s inst).write = some (p, n) →
      ∀ i < image.length, ∀ j < n, base + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j) :
    ImageLoaded base (step inst s).mem := by
  by_cases store : inst = ⟨.mov .q (.mem {base := some .rsi}) (.reg .rax), 3⟩
  · subst inst
    have obs : (observe s ⟨.mov .q (.mem {base := some .rsi}) (.reg .rax), 3⟩).write = some (s.regs.rsi, 8) := by
      simp [observe, Ea.addr, Ea.offset, Regs.get]
    rw [(store_effect s running).1]
    exact preserve_image_writeN loaded s.regs.rsi s.regs.rax 8 (apart _ _ obs)
  · rw [nonstore_mem s inst running leaf store]
    exact loaded

theorem fetch_peer {base : Val} {original patched : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch original patched a b)
    (outside : ∀ i, i < image.length → base + BitVec.ofNat 64 i ≠ a) :
    fetch base patched = fetch base original := by
  have pc := congrArg Cpu.rip related.1
  have bytes : memoryImage base patched.mem = memoryImage base original.mem := by
    unfold memoryImage
    apply List.map_congr_left
    intro i member
    rw [related.2, Mem.read_write_ne _ _ _ _ (outside i (List.mem_range.mp member))]
  unfold fetch
  rw [pc, bytes]

/-- A disjoint peer write may be moved across any fetched prefix, retaining
its exact observations and the final bytewise memory relation. -/
theorem retires_patch {base : Val} {start finish : Cpu} {trace : List Observation}
    (run : Retires base start trace finish) (loaded : ImageLoaded base start.mem) (a : Val) (b : BitVec 8)
    (code : ∀ i, i < image.length → base + BitVec.ofNat 64 i ≠ a)
    (imageFrame : ∀ e ∈ trace, ∀ p n, e.write = some (p, n) →
      ∀ i < image.length, ∀ j < n, base + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j)
    (read : ∀ e ∈ trace, ∀ p n, e.read = some (p, n) → ∀ i, i < n → p + BitVec.ofNat 64 i ≠ a)
    (write : ∀ e ∈ trace, ∀ p n, e.write = some (p, n) → ∀ i, i < n → a ≠ p + BitVec.ofNat 64 i)
    (patchedStart : Cpu) (initial : RelatedPatch start patchedStart a b) :
    ∃ patchedFinish, Retires base patchedStart trace patchedFinish ∧ RelatedPatch finish patchedFinish a b := by
  induction run generalizing patchedStart with
  | done => exact ⟨patchedStart, .done _, initial⟩
  | @next s final i tail running fetched rest ih =>
    have leaf := fetch_member loaded fetched
    have same := step_peer initial running i leaf (read _ List.mem_cons_self) (write _ List.mem_cons_self)
    have nextLoaded := step_image base s i loaded running leaf (imageFrame _ List.mem_cons_self)
    obtain ⟨later, remaining, related⟩ :=
      ih nextLoaded (fun e h => imageFrame e (List.mem_cons_of_mem _ h))
        (fun e h => read e (List.mem_cons_of_mem _ h)) (fun e h => write e (List.mem_cons_of_mem _ h)) _ same
    have live : patchedStart.ms = none := (congrArg Cpu.ms initial.1).trans running
    have mapped := (fetch_peer initial code).trans fetched
    have observed : observe patchedStart i = observe s i :=
      (congrArg (fun state => observe state i) initial.1).trans (observe_mem _ _ _)
    exact ⟨later, observed ▸ Retires.next live mapped remaining, related⟩

/-- The trace reads only the input word and the caller return word, and writes
only the output word. This fact supplies the concurrent ownership footprint. -/
theorem callTrace_footprint (base : Val) (s : Cpu) (event : Observation)
    (member : event ∈ callTrace base s) :
    (event.read = none ∨ event.read = some (s.regs.rdi, 8) ∨ event.read = some (s.regs.rsp, 8)) ∧
    (event.write = none ∨ event.write = some (s.regs.rsi, 8)) := by
  simp only [callTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatten] at member
  rcases member with ((rfl | rfl) | ⟨xs, xsMember, h⟩) | h
  · simp
  · simp
  · have eq : xs = iterationTrace base := List.eq_of_mem_replicate xsMember
    subst xs
    simp only [iterationTrace, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> simp
  · simp only [finishTrace, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> simp

/-- An invocation remains valid and retains its exact trace under a peer byte
write outside code, input, output, and return-slot footprints. -/
theorem invocation_peer (base : Val) (s final : Cpu) (run : invoke s = some final)
    (loaded : ImageLoaded base s.mem) (running : s.ms = none) (entry : s.rip = base)
    (loopTarget : canonical (s.rip + 8#64) = true)
    (exitTarget : canonical (s.rip + 26#64) = true)
    (codeSeparate : ∀ i < image.length, ∀ j < 8, base + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j)
    (a : Val) (b : BitVec 8)
    (code : ∀ i < image.length, base + BitVec.ofNat 64 i ≠ a)
    (input : ∀ i < 8, s.regs.rdi + BitVec.ofNat 64 i ≠ a)
    (stack : ∀ i < 8, s.regs.rsp + BitVec.ofNat 64 i ≠ a)
    (output : ∀ i < 8, a ≠ s.regs.rsi + BitVec.ofNat 64 i) :
    ∃ patchedFinal, Retires base {s with mem := s.mem.write a b} (callTrace base s) patchedFinal ∧
      RelatedPatch final patchedFinal a b := by
  have trace := invoke_trace base s final run loaded running entry loopTarget exitTarget codeSeparate
  apply retires_patch trace loaded a b code
  · intro e member p n write i hi j hj
    have foot := (callTrace_footprint base s e member).2
    rcases foot with absent | present
    · rw [absent] at write; contradiction
    · rw [present] at write
      cases write
      exact codeSeparate i hi j hj
  · intro e member p n read i hi
    have foot := (callTrace_footprint base s e member).1
    rcases foot with absent | here | here
    · rw [absent] at read; contradiction
    · rw [here] at read; cases read; exact input i hi
    · rw [here] at read; cases read; exact stack i hi
  · intro e member p n write i hi
    have foot := (callTrace_footprint base s e member).2
    rcases foot with absent | here
    · rw [absent] at write; contradiction
    · rw [here] at write; cases write; exact output i hi
  · exact ⟨rfl, fun _ => rfl⟩

/-- The candidate image persists over a trace whose writes are code-disjoint. -/
theorem Retires.loaded {base : Val} {s t : Cpu} {events : List Observation}
    (run : Retires base s events t) (loaded : ImageLoaded base s.mem)
    (frame : ∀ e ∈ events, ∀ p n, e.write = some (p,n) →
      ∀ i < image.length, ∀ j < n, base + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j) :
    ImageLoaded base t.mem := by
  induction run with
  | done => exact loaded
  | next running fetched rest ih =>
    have leaf := fetch_member loaded fetched
    apply ih (step_image base _ _ loaded running leaf (frame _ List.mem_cons_self))
    intro e member
    exact frame e (List.mem_cons_of_mem _ member)

/-- Actual x86 steps interleaved with byte stores from other calls. -/

theorem Retires.toInterleaves {base : Val} {s t : Cpu} {events : List Observation}
    (run : Retires base s events t) : Interleaves base s events t := by
  induction run with
  | done => exact .done _
  | next running fetched rest ih => exact .cpu running fetched ih

theorem Retires.prependInterleaves {base : Val} {s mid t : Cpu} {before after : List Observation}
    (front : Retires base s before mid) (tail : Interleaves base mid after t) :
    Interleaves base s (before ++ after) t := by
  induction front with
  | done => simpa using tail
  | next running fetched rest ih => exact .cpu running fetched (ih tail)

/-- Insert one permitted peer store at any chosen instruction boundary. -/
theorem retires_insert_peer {base : Val} {s mid t : Cpu} {before after : List Observation}
    (front : Retires base s before mid) (tail : Retires base mid after t)
    (loaded : ImageLoaded base s.mem) (a : Val) (b : BitVec 8)
    (code : ∀ i < image.length, base + BitVec.ofNat 64 i ≠ a)
    (frame : ∀ e ∈ before ++ after, ∀ p n, e.write = some (p,n) →
      ∀ i < image.length, ∀ j < n, base + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j)
    (read : ∀ e ∈ after, ∀ p n, e.read = some (p,n) → ∀ i < n, p + BitVec.ofNat 64 i ≠ a)
    (write : ∀ e ∈ after, ∀ p n, e.write = some (p,n) → ∀ i < n, a ≠ p + BitVec.ofNat 64 i) :
    ∃ final, Interleaves base s (before ++ after) final ∧ RelatedPatch t final a b := by
  have midLoaded := front.loaded loaded (fun e member => frame e (List.mem_append_left _ member))
  have tailFrame : ∀ e ∈ after, ∀ p n, e.write = some (p,n) →
      ∀ i < image.length, ∀ j < n, base + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j :=
    fun e member => frame e (List.mem_append_right _ member)
  obtain ⟨final, patched, related⟩ := retires_patch tail midLoaded a b code tailFrame read write ({mid with mem := mid.mem.write a b} : Cpu) ⟨rfl, fun _ => rfl⟩
  have afterRun : Interleaves base mid after final := .peer a b patched.toInterleaves
  have join := front.prependInterleaves afterRun
  exact ⟨final, join, related⟩

/-- Execute peer writes in their scheduled order. -/

theorem StateEq.refl (s : Cpu) : StateEq s s := ⟨rfl, fun _ => rfl⟩

theorem StateEq.trans {s t u : Cpu} (st : StateEq s t) (tu : StateEq t u) : StateEq s u := by
  constructor
  · rw [tu.1, st.1]
  · intro p; exact (tu.2 p).trans (st.2 p)

theorem StateEq.writes {s t : Cpu} (same : StateEq s t) (writes : List (Val × BitVec 8)) :
    StateEq (applyStateWrites s writes) (applyStateWrites t writes) := by
  induction writes generalizing s t with
  | nil => exact same
  | cons w rest ih =>
    change StateEq (applyStateWrites {s with mem := s.mem.write w.1 w.2} rest)
      (applyStateWrites {t with mem := t.mem.write w.1 w.2} rest)
    apply ih
    constructor
    · rw [same.1]
    · exact readEq_patch same.2 _ _

theorem loaded_peer {base : Val} {s : Cpu} {a : Val} {b : BitVec 8}
    (loaded : ImageLoaded base s.mem)
    (code : ∀ i < image.length, base + BitVec.ofNat 64 i ≠ a) :
    ImageLoaded base (s.mem.write a b) := by
  unfold ImageLoaded memoryImage at loaded ⊢
  apply Eq.trans _ loaded
  apply List.map_congr_left
  intro i member
  rw [Mem.read_write_ne _ _ _ _ (code i (List.mem_range.mp member))]

/-- A finite batch of peer writes can be moved across a fetched trace. -/
theorem retires_patches {base : Val} {s t : Cpu} {events : List Observation}
    (run : Retires base s events t) (loaded : ImageLoaded base s.mem)
    (writes : List (Val × BitVec 8))
    (code : ∀ w ∈ writes, ∀ i < image.length, base + BitVec.ofNat 64 i ≠ w.1)
    (frame : ∀ e ∈ events, ∀ p n, e.write = some (p,n) →
      ∀ i < image.length, ∀ j < n, base + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j)
    (read : ∀ w ∈ writes, ∀ e ∈ events, ∀ p n, e.read = some (p,n) → ∀ i < n, p + BitVec.ofNat 64 i ≠ w.1)
    (write : ∀ w ∈ writes, ∀ e ∈ events, ∀ p n, e.write = some (p,n) → ∀ i < n, w.1 ≠ p + BitVec.ofNat 64 i) :
    ∃ final, Retires base (applyStateWrites s writes) events final ∧ StateEq (applyStateWrites t writes) final := by
  induction writes generalizing s t with
  | nil => exact ⟨t, run, StateEq.refl t⟩
  | cons w rest ih =>
    obtain ⟨middle, replay, relation⟩ := retires_patch run loaded w.1 w.2 (code w (by simp)) frame
      (read w (by simp)) (write w (by simp)) ({s with mem := s.mem.write w.1 w.2} : Cpu) ⟨rfl, fun _ => rfl⟩
    have nextLoaded := loaded_peer (b := w.2) loaded (code w (by simp))
    have nextCode : ∀ z ∈ rest, ∀ i < image.length, base + BitVec.ofNat 64 i ≠ z.1 := by
      intro z member; exact code z (by simp [member])
    have nextRead : ∀ z ∈ rest, ∀ e ∈ events, ∀ p n, e.read = some (p,n) → ∀ i < n, p + BitVec.ofNat 64 i ≠ z.1 := by
      intro z member; exact read z (by simp [member])
    have nextWrite : ∀ z ∈ rest, ∀ e ∈ events, ∀ p n, e.write = some (p,n) → ∀ i < n, z.1 ≠ p + BitVec.ofNat 64 i := by
      intro z member; exact write z (by simp [member])
    obtain ⟨final, later, same⟩ := ih replay nextLoaded nextCode nextRead nextWrite
    change Retires base (applyStateWrites {s with mem := s.mem.write w.1 w.2} rest) events final at later
    have middleEq : StateEq {t with mem := t.mem.write w.1 w.2} middle := relation
    have finalEq := (middleEq.writes rest).trans same
    exact ⟨final, later, finalEq⟩

theorem applyStateWrites_append (s : Cpu) (left right : List (Val × BitVec 8)) :
    applyStateWrites s (left ++ right) = applyStateWrites (applyStateWrites s left) right := by
  simp [applyStateWrites, List.foldl_append]

theorem peers_before {base : Val} {s t : Cpu} {events : List Observation}
    (writes : List (Val × BitVec 8))
    (run : Interleaves base (applyStateWrites s writes) events t) : Interleaves base s events t := by
  induction writes generalizing s with
  | nil => exact run
  | cons w tail ih => exact .peer w.1 w.2 (ih run)

theorem loaded_writes {base : Val} {s : Cpu} (loaded : ImageLoaded base s.mem)
    (writes : List (Val × BitVec 8))
    (code : ∀ w ∈ writes, ∀ i < image.length, base + BitVec.ofNat 64 i ≠ w.1) :
    ImageLoaded base (applyStateWrites s writes).mem := by
  induction writes generalizing s with
  | nil => exact loaded
  | cons w rest ih =>
    apply ih (loaded_peer (b := w.2) loaded (code w (by simp)))
    intro z member; exact code z (by simp [member])

theorem Retires.uncons {base : Val} {s t : Cpu} {event : Observation} {rest : List Observation}
    (run : Retires base s (event :: rest) t) :
    ∃ i, s.ms = none ∧ fetch base s = some i ∧ observe s i = event ∧ Retires base (step i s) rest t := by
  cases run with
  | next running fetched tail => exact ⟨_, running, fetched, rfl, tail⟩

/-- Every finite schedule of disjoint peer writes at instruction boundaries is
realized by actual fetched steps, with the same trace and bytewise final memory. -/
theorem retires_schedule {base : Val} {s t : Cpu} {events : List Observation}
    (run : Retires base s events t) (loaded : ImageLoaded base s.mem)
    (slots : List (List (Val × BitVec 8))) (size : slots.length = events.length + 1)
    (code : ∀ w ∈ slots.flatten, ∀ i < image.length, base + BitVec.ofNat 64 i ≠ w.1)
    (frame : ∀ e ∈ events, ∀ p n, e.write = some (p,n) →
      ∀ i < image.length, ∀ j < n, base + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j)
    (read : ∀ w ∈ slots.flatten, ∀ e ∈ events, ∀ p n, e.read = some (p,n) → ∀ i < n, p + BitVec.ofNat 64 i ≠ w.1)
    (write : ∀ w ∈ slots.flatten, ∀ e ∈ events, ∀ p n, e.write = some (p,n) → ∀ i < n, w.1 ≠ p + BitVec.ofNat 64 i) :
    ∃ final, Interleaves base s events final ∧ StateEq (applyStateWrites t slots.flatten) final := by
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
        exact ⟨applyStateWrites s first, peers_before first (.done _), StateEq.refl _⟩
  | cons event rest ih =>
    cases run with
    | @next initial final inst remaining running fetched tail =>
      cases slots with
      | nil => simp at size
      | cons first later =>
        have laterSize : later.length = rest.length + 1 := by simpa using size
        have firstCode : ∀ w ∈ first, ∀ i < image.length, base + BitVec.ofNat 64 i ≠ w.1 := by
          intro w member; apply code w; simp [member]
        have firstRead : ∀ w ∈ first, ∀ e ∈ observe s inst :: rest, ∀ p n, e.read = some (p,n) → ∀ i < n, p + BitVec.ofNat 64 i ≠ w.1 := by
          intro w member; apply read w; simp [member]
        have firstWrite : ∀ w ∈ first, ∀ e ∈ observe s inst :: rest, ∀ p n, e.write = some (p,n) → ∀ i < n, w.1 ≠ p + BitVec.ofNat 64 i := by
          intro w member; apply write w; simp [member]
        have laterCode : ∀ w ∈ later.flatten, ∀ i < image.length, base + BitVec.ofNat 64 i ≠ w.1 := by
          intro w member; apply code w; simp [member]
        have laterRead : ∀ w ∈ later.flatten, ∀ e ∈ rest, ∀ p n, e.read = some (p,n) → ∀ i < n, p + BitVec.ofNat 64 i ≠ w.1 := by
          intro w member e eMember; apply read w <;> simp [member, eMember]
        have laterWrite : ∀ w ∈ later.flatten, ∀ e ∈ rest, ∀ p n, e.write = some (p,n) → ∀ i < n, w.1 ≠ p + BitVec.ofNat 64 i := by
          intro w member e eMember; apply write w <;> simp [member, eMember]
        have tailFrame : ∀ e ∈ rest, ∀ p n, e.write = some (p,n) →
          ∀ i < image.length, ∀ j < n, base + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j := by
          intro e member; exact frame e (List.mem_cons_of_mem _ member)
        obtain ⟨middle, replay, middleEq⟩ := retires_patches (Retires.next running fetched tail) loaded first firstCode frame firstRead firstWrite
        have firstLoaded := loaded_writes loaded first firstCode
        obtain ⟨i, running', fetched', observed, restSteps⟩ := replay.uncons
        have leaf := fetch_member firstLoaded fetched'
        have currentFrame : ∀ p n, (observe (applyStateWrites s first) i).write = some (p,n) →
            ∀ j < image.length, ∀ k < n, base + BitVec.ofNat 64 j ≠ p + BitVec.ofNat 64 k := by
          rw [observed]
          exact frame _ List.mem_cons_self
        have afterLoaded := step_image base _ _ firstLoaded running' leaf currentFrame
        obtain ⟨scheduled, scheduledRun, scheduledEq⟩ := ih restSteps afterLoaded later laterSize laterCode tailFrame laterRead laterWrite
        have all := Interleaves.cpu running' fetched' scheduledRun
        rw [observed] at all
        have combined := peers_before first all
        have finalEq := (middleEq.writes later.flatten).trans scheduledEq
        refine ⟨scheduled, combined, ?_⟩
        simpa [List.flatten_cons, applyStateWrites_append] using finalEq

/-- Resources outside general registers, flags, memory, PC and status. -/

theorem step_ambient (s : Cpu) (inst : Instr) (running : s.ms = none)
    (leaf : inst ∈ instructions) : ambient (step inst s) = ambient s := by
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at leaf
  rcases leaf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [ambient, step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
    Cpu.setRipChecked, Cpu.halt, Ea.addr, Ea.offset, Regs.get, Regs.set]
  all_goals repeat' (first | split | simp_all)

/-- No fetched instruction changes ambient architectural resources. -/
theorem Retires.ambient {base : Val} {s t : Cpu} {events : List Observation}
    (run : Retires base s events t) (loaded : ImageLoaded base s.mem)
    (frame : ∀ e ∈ events, ∀ p n, e.write = some (p,n) →
      ∀ i < image.length, ∀ j < n, base + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j) :
    ambient t = ambient s := by
  induction run with
  | done => rfl
  | next running fetched rest ih =>
    have leaf := fetch_member loaded fetched
    have next := step_image base _ _ loaded running leaf (frame _ List.mem_cons_self)
    have env := step_ambient _ _ running leaf
    exact (ih next (fun e member => frame e (List.mem_cons_of_mem _ member))).trans env

/-- Word readback adapted from asm-discv5 Discv5BucketX86_64Memory. -/
theorem read_written_byte (m : Mem) (base value : Val) (n i : Nat)
    (hi : i < n) (small : n ≤ 8) :
    (m.writeN base value n).read (base + BitVec.ofNat 64 i) = (value >>> (8 * i)).setWidth 8 := by
  induction n generalizing m base value i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      simp only [Nat.mul_zero, BitVec.ushiftRight_zero, BitVec.add_zero]
      unfold Mem.writeN
      rw [writeN_outside, Mem.read_write_same]
      intro j hj same
      have bad : 0#64 = BitVec.ofNat 64 (1 + j) := by
        have shifted : base = base + (BitVec.ofNat 64 1 + BitVec.ofNat 64 j) := by
          rw [← BitVec.add_assoc]
          exact same
        rw [← BitVec.ofNat_add] at shifted
        exact (BitVec.add_right_inj base).mp (by simpa only [BitVec.add_zero] using shifted)
      have natEq := congrArg BitVec.toNat bad
      change 0 = (1 + j) % 2 ^ 64 at natEq
      rw [Nat.mod_eq_of_lt (show 1 + j < 2 ^ 64 by omega)] at natEq
      omega
    | succ i =>
      have addr : base + BitVec.ofNat 64 (i + 1) = (base + 1) + BitVec.ofNat 64 i := by
        rw [BitVec.ofNat_add, BitVec.add_assoc]
        ac_rfl
      unfold Mem.writeN
      rw [addr, ih _ _ _ _ (by omega) (by omega), ← BitVec.shiftRight_add]
      congr 2
      omega

theorem readN_bit (m : Mem) (a : Val) (n byte i : Nat)
    (within : byte < n) (bit : i < 8) (word : 8 * byte + i < 64) :
    (m.readN a n).getLsbD (8 * byte + i) = (m.read (a + BitVec.ofNat 64 byte)).getLsbD i := by
  induction n generalizing a byte with
  | zero => omega
  | succ n ih =>
    rw [Mem.readN, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    cases byte with
    | zero => simp [bit, show i < 64 by omega]
    | succ byte =>
      have ge : ¬8 * (byte + 1) + i < 8 := by omega
      have sub : 8 * (byte + 1) + i - 8 = 8 * byte + i := by omega
      simp only [word, decide_true, ge, decide_false, Bool.not_false, Bool.true_and, sub,
        BitVec.getLsbD_of_ge (m.read a) _ (by omega : 8 ≤ 8 * (byte + 1) + i), Bool.or_false]
      rw [ih _ _ (by omega) (by omega), BitVec.add_assoc, show (1 : Val) = BitVec.ofNat 64 1 from rfl,
        ← BitVec.ofNat_add, Nat.add_comm 1 byte]

theorem read_write_word (m : Mem) (addr value : Val) :
    (m.writeSize .q addr value).readSize .q addr = value := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h : 8 * (i / 8) + i % 8 = i := by omega
  have b : i / 8 < 8 := by omega
  change ((m.writeN addr value 8).readN addr 8).getLsbD i = value.getLsbD i
  calc
    ((m.writeN addr value 8).readN addr 8).getLsbD i =
        ((m.writeN addr value 8).readN addr 8).getLsbD (8 * (i / 8) + i % 8) := by rw [h]
    _ = value.getLsbD i := by
      rw [readN_bit _ _ 8 _ _ b (by omega) (by omega), read_written_byte _ _ _ 8 _ b (by decide),
        BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
      simp [show i % 8 < 8 by omega, h]


end Libp2p.VarintLength.X86_64
