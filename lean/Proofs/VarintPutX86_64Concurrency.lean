import Proofs.VarintPutX86_64

namespace Libp2p.VarintPut.X86_64
open X86
set_option linter.unusedSimpArgs false

def ReadEq (m n : Mem) : Prop := ∀ a, m.read a = n.read a

def applyStateWrites (s : Cpu) (writes : List (Val × BitVec 8)) : Cpu :=
  writes.foldl (fun state w => {state with mem := state.mem.write w.1 w.2}) s

def StateEq (s t : Cpu) : Prop := t = {s with mem := t.mem} ∧ ReadEq t.mem s.mem

inductive Interleaves (base stop : Val) : Cpu → List Observation → Cpu → Prop where
  | done (s : Cpu) : s.rip = stop → Interleaves base stop s [] s
  | cpu {s final : Cpu} {i : Instr} {trace : List Observation} :
      s.ms = none → s.rip ≠ stop → fetch base s = some i →
      Interleaves base stop (step i s) trace final →
      Interleaves base stop s (observe s i :: trace) final
  | peer {s final : Cpu} {trace : List Observation} (a : Val) (b : BitVec 8) :
      s.rip ≠ stop →
      Interleaves base stop {s with mem := s.mem.write a b} trace final →
      Interleaves base stop s trace final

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

private theorem storeWord_state (s : Cpu) (running : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsi}) (.reg .rcx), 3⟩ s =
      {s with mem := s.mem.writeSize .q s.regs.rsi s.regs.rcx, rip := s.rip + 3#64} := by
  have full (v : BitVec 64) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Regs.get, Ea.addr, Ea.offset,
    Value.trunc, Size.mask, full]

private theorem clearWord_state (s : Cpu) (running : s.ms = none) (d : Val) :
    step ⟨.mov .q (.mem {base := some .rsi, disp := d}) (.imm 0), 8⟩ s =
      {s with mem := s.mem.writeSize .q (s.regs.rsi + d) 0, rip := s.rip + 8#64} := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Regs.get, Ea.addr, Ea.offset,
    Value.trunc, Size.mask, BitVec.and_allOnes]

private theorem storeByte_state (s : Cpu) (running : s.ms = none) (r : GPR) :
    step ⟨.mov .b (.mem {base := some .rcx}) (.reg r), 2⟩ s =
      {s with mem := s.mem.writeSize .b s.regs.rcx (s.getReg .b r), rip := s.rip + 2#64} := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Regs.get, Ea.addr, Ea.offset]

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
  rcases leaf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  by_cases word : inst = ⟨.mov .q (.mem {base := some .rsi}) (.reg .rcx), 3⟩
  · subst inst
    rw [storeWord_state s running, storeWord_state {s with mem := m} running]
    have obs : (observe s ⟨.mov .q (.mem {base := some .rsi}) (.reg .rcx), 3⟩).write = some (s.regs.rsi, 8) := by
      simp [observe, Ea.addr, Ea.offset, Regs.get]
    exact ⟨rfl, writeN_commute memory _ _ _ (noWrite _ _ obs)⟩
  by_cases clear8 : inst = ⟨.mov .q (.mem {base := some .rsi, disp := 8#64}) (.imm 0), 8⟩
  · subst inst
    rw [clearWord_state s running 8#64, clearWord_state {s with mem := m} running 8#64]
    have obs : (observe s ⟨.mov .q (.mem {base := some .rsi, disp := 8#64}) (.imm 0), 8⟩).write = some (s.regs.rsi + 8#64, 8) := by
      simp [observe, Ea.addr, Ea.offset, Regs.get]
    exact ⟨rfl, writeN_commute memory _ _ _ (noWrite _ _ obs)⟩
  by_cases clear16 : inst = ⟨.mov .q (.mem {base := some .rsi, disp := 16#64}) (.imm 0), 8⟩
  · subst inst
    rw [clearWord_state s running 16#64, clearWord_state {s with mem := m} running 16#64]
    have obs : (observe s ⟨.mov .q (.mem {base := some .rsi, disp := 16#64}) (.imm 0), 8⟩).write = some (s.regs.rsi + 16#64, 8) := by
      simp [observe, Ea.addr, Ea.offset, Regs.get]
    exact ⟨rfl, writeN_commute memory _ _ _ (noWrite _ _ obs)⟩
  by_cases continued : inst = ⟨.mov .b (.mem {base := some .rcx}) (.reg .rax), 2⟩
  · subst inst
    rw [storeByte_state s running .rax, storeByte_state {s with mem := m} running .rax]
    have obs : (observe s ⟨.mov .b (.mem {base := some .rcx}) (.reg .rax), 2⟩).write = some (s.regs.rcx, 1) := by
      simp [observe, Ea.addr, Ea.offset, Regs.get]
    exact ⟨rfl, writeN_commute memory _ _ _ (noWrite _ _ obs)⟩
  by_cases terminal : inst = ⟨.mov .b (.mem {base := some .rcx}) (.reg .rdx), 2⟩
  · subst inst
    rw [storeByte_state s running .rdx, storeByte_state {s with mem := m} running .rdx]
    have obs : (observe s ⟨.mov .b (.mem {base := some .rcx}) (.reg .rdx), 2⟩).write = some (s.regs.rcx, 1) := by
      simp [observe, Ea.addr, Ea.offset, Regs.get]
    exact ⟨rfl, writeN_commute memory _ _ _ (noWrite _ _ obs)⟩
  have neutral : (observe s inst).read = none ∧ (observe s inst).write = none := by
    simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at leaf
    rcases leaf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | contradiction
    | exact ⟨rfl, rfl⟩
  rw [neutral_mem s m inst running leaf neutral]
  have sameMem : (step inst s).mem = s.mem := by
    have h := congrArg Cpu.mem (neutral_mem s s.mem inst running leaf neutral)
    exact h
  exact ⟨rfl, by change ReadEq m ((step inst s).mem.write a b); rw [sameMem]; exact memory⟩

/-- A fetched instruction from the pinned image is one of the nineteen listed sites. -/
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

theorem step_image (base : Val) (s : Cpu) (inst : Instr) (loaded : ImageLoaded base s.mem)
    (running : s.ms = none) (leaf : inst ∈ instructions)
    (apart : ∀ p n, (observe s inst).write = some (p, n) →
      ∀ i < image.length, ∀ j < n, base + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j) :
    ImageLoaded base (step inst s).mem := by
  by_cases word : inst = ⟨.mov .q (.mem {base := some .rsi}) (.reg .rcx), 3⟩
  · subst inst
    have obs : (observe s ⟨.mov .q (.mem {base := some .rsi}) (.reg .rcx), 3⟩).write = some (s.regs.rsi, 8) := by
      simp [observe, Ea.addr, Ea.offset, Regs.get]
    rw [storeWord_state s running]
    exact preserve_image_writeN loaded _ _ 8 (apart _ _ obs)
  by_cases clear8 : inst = ⟨.mov .q (.mem {base := some .rsi, disp := 8#64}) (.imm 0), 8⟩
  · subst inst
    have obs : (observe s ⟨.mov .q (.mem {base := some .rsi, disp := 8#64}) (.imm 0), 8⟩).write = some (s.regs.rsi + 8#64, 8) := by
      simp [observe, Ea.addr, Ea.offset, Regs.get]
    rw [clearWord_state s running 8#64]
    exact preserve_image_writeN loaded _ _ 8 (apart _ _ obs)
  by_cases clear16 : inst = ⟨.mov .q (.mem {base := some .rsi, disp := 16#64}) (.imm 0), 8⟩
  · subst inst
    have obs : (observe s ⟨.mov .q (.mem {base := some .rsi, disp := 16#64}) (.imm 0), 8⟩).write = some (s.regs.rsi + 16#64, 8) := by
      simp [observe, Ea.addr, Ea.offset, Regs.get]
    rw [clearWord_state s running 16#64]
    exact preserve_image_writeN loaded _ _ 8 (apart _ _ obs)
  by_cases continued : inst = ⟨.mov .b (.mem {base := some .rcx}) (.reg .rax), 2⟩
  · subst inst
    have obs : (observe s ⟨.mov .b (.mem {base := some .rcx}) (.reg .rax), 2⟩).write = some (s.regs.rcx, 1) := by
      simp [observe, Ea.addr, Ea.offset, Regs.get]
    rw [storeByte_state s running .rax]
    exact preserve_image_writeN loaded _ _ 1 (apart _ _ obs)
  by_cases terminal : inst = ⟨.mov .b (.mem {base := some .rcx}) (.reg .rdx), 2⟩
  · subst inst
    have obs : (observe s ⟨.mov .b (.mem {base := some .rcx}) (.reg .rdx), 2⟩).write = some (s.regs.rcx, 1) := by
      simp [observe, Ea.addr, Ea.offset, Regs.get]
    rw [storeByte_state s running .rdx]
    exact preserve_image_writeN loaded _ _ 1 (apart _ _ obs)
  have noStore : (step inst s).mem = s.mem := by
    simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at leaf
    rcases leaf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try contradiction
    all_goals simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.readMem, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      Cpu.setRipChecked, Cpu.halt, Ea.addr, Ea.offset, Regs.get, Regs.set]
    all_goals split <;> simp_all
    all_goals split <;> rfl
  rwa [noStore]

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
theorem replay_patch {base stop : Val} {start finish : Cpu} {trace : List Observation}
    (run : Replay base stop start trace finish) (loaded : ImageLoaded base start.mem) (a : Val) (b : BitVec 8)
    (code : ∀ i, i < image.length → base + BitVec.ofNat 64 i ≠ a)
    (imageFrame : ∀ e ∈ trace, ∀ p n, e.write = some (p, n) →
      ∀ i < image.length, ∀ j < n, base + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j)
    (read : ∀ e ∈ trace, ∀ p n, e.read = some (p, n) → ∀ i, i < n → p + BitVec.ofNat 64 i ≠ a)
    (write : ∀ e ∈ trace, ∀ p n, e.write = some (p, n) → ∀ i, i < n → a ≠ p + BitVec.ofNat 64 i)
    (patchedStart : Cpu) (initial : RelatedPatch start patchedStart a b) :
    ∃ patchedFinish, Replay base stop patchedStart trace patchedFinish ∧ RelatedPatch finish patchedFinish a b := by
  induction run generalizing patchedStart with
  | done _ returned =>
    exact ⟨patchedStart, .done _ ((congrArg Cpu.rip initial.1).trans returned), initial⟩
  | @next s final i tail running before fetched rest ih =>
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
    have before' : patchedStart.rip ≠ stop := fun hit => before ((congrArg Cpu.rip initial.1).symm.trans hit)
    exact ⟨later, observed ▸ Replay.next live before' mapped remaining, related⟩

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
theorem replay_patches {base stop : Val} {s t : Cpu} {events : List Observation}
    (run : Replay base stop s events t) (loaded : ImageLoaded base s.mem)
    (writes : List (Val × BitVec 8))
    (code : ∀ w ∈ writes, ∀ i < image.length, base + BitVec.ofNat 64 i ≠ w.1)
    (frame : ∀ e ∈ events, ∀ p n, e.write = some (p,n) →
      ∀ i < image.length, ∀ j < n, base + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j)
    (read : ∀ w ∈ writes, ∀ e ∈ events, ∀ p n, e.read = some (p,n) → ∀ i < n, p + BitVec.ofNat 64 i ≠ w.1)
    (write : ∀ w ∈ writes, ∀ e ∈ events, ∀ p n, e.write = some (p,n) → ∀ i < n, w.1 ≠ p + BitVec.ofNat 64 i) :
    ∃ final, Replay base stop (applyStateWrites s writes) events final ∧ StateEq (applyStateWrites t writes) final := by
  induction writes generalizing s t with
  | nil => exact ⟨t, run, StateEq.refl t⟩
  | cons w rest ih =>
    obtain ⟨middle, replay, relation⟩ := replay_patch run loaded w.1 w.2 (code w (by simp)) frame
      (read w (by simp)) (write w (by simp)) ({s with mem := s.mem.write w.1 w.2} : Cpu) ⟨rfl, fun _ => rfl⟩
    have nextLoaded := loaded_peer (b := w.2) loaded (code w (by simp))
    have nextCode : ∀ z ∈ rest, ∀ i < image.length, base + BitVec.ofNat 64 i ≠ z.1 := by
      intro z member; exact code z (by simp [member])
    have nextRead : ∀ z ∈ rest, ∀ e ∈ events, ∀ p n, e.read = some (p,n) → ∀ i < n, p + BitVec.ofNat 64 i ≠ z.1 := by
      intro z member; exact read z (by simp [member])
    have nextWrite : ∀ z ∈ rest, ∀ e ∈ events, ∀ p n, e.write = some (p,n) → ∀ i < n, z.1 ≠ p + BitVec.ofNat 64 i := by
      intro z member; exact write z (by simp [member])
    obtain ⟨final, later, same⟩ := ih replay nextLoaded nextCode nextRead nextWrite
    change Replay base stop (applyStateWrites {s with mem := s.mem.write w.1 w.2} rest) events final at later
    have middleEq : StateEq {t with mem := t.mem.write w.1 w.2} middle := relation
    have finalEq := (middleEq.writes rest).trans same
    exact ⟨final, later, finalEq⟩

theorem applyStateWrites_append (s : Cpu) (left right : List (Val × BitVec 8)) :
    applyStateWrites s (left ++ right) = applyStateWrites (applyStateWrites s left) right := by
  simp [applyStateWrites, List.foldl_append]

theorem peers_before {base stop : Val} {s t : Cpu} {events : List Observation}
    (writes : List (Val × BitVec 8)) (before : s.rip ≠ stop)
    (run : Interleaves base stop (applyStateWrites s writes) events t) : Interleaves base stop s events t := by
  induction writes generalizing s with
  | nil => exact run
  | cons w tail ih => exact .peer w.1 w.2 before (ih before run)

theorem loaded_writes {base : Val} {s : Cpu} (loaded : ImageLoaded base s.mem)
    (writes : List (Val × BitVec 8))
    (code : ∀ w ∈ writes, ∀ i < image.length, base + BitVec.ofNat 64 i ≠ w.1) :
    ImageLoaded base (applyStateWrites s writes).mem := by
  induction writes generalizing s with
  | nil => exact loaded
  | cons w rest ih =>
    apply ih (loaded_peer (b := w.2) loaded (code w (by simp)))
    intro z member; exact code z (by simp [member])

theorem Replay.uncons {base stop : Val} {s t : Cpu} {event : Observation} {rest : List Observation}
    (run : Replay base stop s (event :: rest) t) :
    ∃ i, s.ms = none ∧ s.rip ≠ stop ∧ fetch base s = some i ∧ observe s i = event ∧ Replay base stop (step i s) rest t := by
  cases run with
  | next running before fetched tail => exact ⟨_, running, before, fetched, rfl, tail⟩

/-- Every finite schedule of disjoint peer writes at instruction boundaries is
realized by actual fetched steps, with the same trace and bytewise final memory. -/
theorem replay_schedule {base stop : Val} {s t : Cpu} {events : List Observation}
    (run : Replay base stop s events t) (loaded : ImageLoaded base s.mem)
    (slots : List (List (Val × BitVec 8))) (size : slots.length = events.length)
    (code : ∀ w ∈ slots.flatten, ∀ i < image.length, base + BitVec.ofNat 64 i ≠ w.1)
    (frame : ∀ e ∈ events, ∀ p n, e.write = some (p,n) →
      ∀ i < image.length, ∀ j < n, base + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j)
    (read : ∀ w ∈ slots.flatten, ∀ e ∈ events, ∀ p n, e.read = some (p,n) → ∀ i < n, p + BitVec.ofNat 64 i ≠ w.1)
    (write : ∀ w ∈ slots.flatten, ∀ e ∈ events, ∀ p n, e.write = some (p,n) → ∀ i < n, w.1 ≠ p + BitVec.ofNat 64 i) :
    ∃ final, Interleaves base stop s events final ∧ StateEq (applyStateWrites t slots.flatten) final := by
  induction events generalizing s t slots with
  | nil =>
    cases run with
    | done _ returned =>
      cases slots with
      | nil => exact ⟨s, .done _ returned, StateEq.refl _⟩
      | cons _ _ => simp at size
  | cons event rest ih =>
    cases run with
    | @next initial final inst remaining running before fetched tail =>
      cases slots with
      | nil => simp at size
      | cons first later =>
        have laterSize : later.length = rest.length := by simpa using size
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
        obtain ⟨middle, replay, middleEq⟩ := replay_patches (Replay.next running before fetched tail) loaded first firstCode frame firstRead firstWrite
        have firstLoaded := loaded_writes loaded first firstCode
        obtain ⟨i, running', before', fetched', observed, restSteps⟩ := replay.uncons
        have leaf := fetch_member firstLoaded fetched'
        have currentFrame : ∀ p n, (observe (applyStateWrites s first) i).write = some (p,n) →
            ∀ j < image.length, ∀ k < n, base + BitVec.ofNat 64 j ≠ p + BitVec.ofNat 64 k := by
          rw [observed]
          exact frame _ List.mem_cons_self
        have afterLoaded := step_image base _ _ firstLoaded running' leaf currentFrame
        obtain ⟨scheduled, scheduledRun, scheduledEq⟩ := ih restSteps afterLoaded later laterSize laterCode tailFrame laterRead laterWrite
        have all := Interleaves.cpu running' before' fetched' scheduledRun
        rw [observed] at all
        have combined := peers_before first before all
        have finalEq := (middleEq.writes later.flatten).trans scheduledEq
        refine ⟨scheduled, combined, ?_⟩
        simpa [List.flatten_cons, applyStateWrites_append] using finalEq

private theorem applyStateWrites_read (s : Cpu) (writes : List (Val × BitVec 8)) (a : Val)
    (away : ∀ w ∈ writes, w.1 ≠ a) : (applyStateWrites s writes).mem.read a = s.mem.read a := by
  induction writes generalizing s with
  | nil => rfl
  | cons first rest ih =>
    change (applyStateWrites {s with mem := s.mem.write first.1 first.2} rest).mem.read a = _
    rw [ih _ (fun w member => away w (List.mem_cons_of_mem _ member))]
    exact Mem.read_write_ne _ _ _ _ (Ne.symm (away first List.mem_cons_self))

private theorem applyStateWrites_read_congr (s t : Cpu) (writes : List (Val × BitVec 8)) (a : Val)
    (same : s.mem.read a = t.mem.read a) :
    (applyStateWrites s writes).mem.read a = (applyStateWrites t writes).mem.read a := by
  induction writes generalizing s t with
  | nil => exact same
  | cons first rest ih =>
    apply ih
    change (s.mem.write first.1 first.2).read a = (t.mem.write first.1 first.2).read a
    by_cases address : a = first.1
    · subst a
      simp
    · simpa only [Mem.read_write_ne _ _ _ _ address] using same

private theorem applyStateWrites_cpu (s : Cpu) (writes : List (Val × BitVec 8)) :
    applyStateWrites s writes = {s with mem := (applyStateWrites s writes).mem} := by
  induction writes generalizing s with
  | nil => rfl
  | cons first rest ih =>
    exact ih {s with mem := s.mem.write first.1 first.2}

/-- The finite schedule is admitted using only the entry memory regions. -/
theorem actual_scheduled_reference (base : Val) (s : Cpu) (loaded : ImageLoaded base s.mem)
    (running : s.ms = none) (entry : s.rip = base)
    (loopTarget : canonical (base + 23#64) = true)
    (exitTarget : canonical (base + 50#64) = true)
    (codeApart : ∀ i < image.length, ∀ j < 24,
      base + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j)
    (stackApart : ∀ i < 8, ∀ j < 24,
      s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j)
    (returnCanonical : canonical (s.mem.readSize .q s.regs.rsp) = true)
    (returnOutside : ((s.mem.readSize .q s.regs.rsp) - base).toNat ∉ offsets) :
    let value := UInt64.ofBitVec (s.mem.readSize .q s.regs.rdi)
    let bytes := (Libp2p.VarintPut.reference value).map UInt8.toBitVec
    let cleared := (s.mem.writeSize .q (s.regs.rsi + 8) 0).writeSize .q (s.regs.rsi + 16) 0
    let memory := (writeBytes cleared (s.regs.rsi + 8) bytes).writeSize .q s.regs.rsi
      (BitVec.ofNat 64 bytes.length)
    let trace := callTrace base s
    trace.length ≤ 85 ∧
      ∀ slots : List (List (Val × BitVec 8)), slots.length = trace.length →
        (∀ w ∈ slots.flatten, ∀ i < image.length, base + BitVec.ofNat 64 i ≠ w.1) →
        (∀ w ∈ slots.flatten, ¬ CallRead s w.1) →
        (∀ w ∈ slots.flatten, ¬ Region s.regs.rsi 24 w.1) →
        ∃ final, Interleaves base (s.mem.readSize .q s.regs.rsp) s trace final ∧
          final.regs.rax = 0 ∧ final.regs.rsp = s.regs.rsp + 8 ∧
          final.rip = s.mem.readSize .q s.regs.rsp ∧ final.ms = none ∧
          preservedRegs final.regs = preservedRegs s.regs ∧
          (∀ a, Region s.regs.rsi 24 a → final.mem.read a = memory.read a) ∧
          (∀ a, ¬ Region s.regs.rsi 24 a →
            final.mem.read a = (applyStateWrites s slots.flatten).mem.read a) := by
  obtain ⟨limit, run, footprint, memory, status, stack, pc, running', regs, frame⟩ :=
    actual_trace_reference_frame base s loaded running entry loopTarget exitTarget
      codeApart stackApart returnCanonical returnOutside
  let trace := callTrace base s
  refine ⟨limit, fun slots size code reads writes => ?_⟩
  have storeCode : ∀ e ∈ trace, ∀ p n, e.write = some (p, n) →
      ∀ i < image.length, ∀ j < n, base + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j := by
    intro e member p n written i hi j hj
    obtain ⟨k, hk, same⟩ := (footprint e member).2 p n written j hj
    rw [same]
    exact codeApart i hi k hk
  have disjointReads : ∀ w ∈ slots.flatten, ∀ e ∈ trace, ∀ p n, e.read = some (p, n) →
      ∀ i < n, p + BitVec.ofNat 64 i ≠ w.1 := by
    intro w member e seen p n read i hi same
    exact reads w member (same ▸ (footprint e seen).1 p n read i hi)
  have disjointWrites : ∀ w ∈ slots.flatten, ∀ e ∈ trace, ∀ p n, e.write = some (p, n) →
      ∀ i < n, w.1 ≠ p + BitVec.ofNat 64 i := by
    intro w member e seen p n write i hi same
    exact writes w member (same.symm ▸ (footprint e seen).2 p n write i hi)
  obtain ⟨final, executed, equal⟩ :=
    replay_schedule run loaded slots size code storeCode disjointReads disjointWrites
  have finalCPU : final = {executeLoop 9 (enter s) with mem := final.mem} :=
    equal.1.trans (congrArg (fun cpu : Cpu => {cpu with mem := final.mem})
      (applyStateWrites_cpu _ _))
  refine ⟨final, executed, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [finalCPU]; exact status
  · rw [finalCPU]; exact stack
  · rw [finalCPU]; exact pc
  · rw [finalCPU]; exact running'
  · rw [finalCPU]; exact regs
  · intro a inside
    rw [equal.2 a, applyStateWrites_read _ _ a, memory]
    intro w member same
    exact writes w member (same.symm ▸ inside)
  · intro a outside
    rw [equal.2 a]
    have same : (executeLoop 9 (enter s)).mem.read a = s.mem.read a :=
      frame a (fun j hj h => outside ⟨j, hj, h⟩)
    exact applyStateWrites_read_congr _ _ _ _ same

def value (s : Cpu) : UInt64 := UInt64.ofBitVec (s.mem.readSize .q s.regs.rdi)
def bytes (s : Cpu) : List (BitVec 8) := (Libp2p.VarintPut.reference (value s)).map UInt8.toBitVec

def resultMemory (s : Cpu) : Mem :=
  let out := s.regs.rsi
  let clear := (s.mem.writeSize .q (out + 8) 0).writeSize .q (out + 16) 0
  (writeBytes clear (out + 8) (bytes s)).writeSize .q out (BitVec.ofNat 64 (bytes s).length)

def payloadByte (s : Cpu) (i : Nat) : BitVec 8 := ((bytes s)[i]?).getD 0

def Output (s : Cpu) (m : Mem) : Prop :=
  (∀ i, i < 8 → m.read (s.regs.rsi + BitVec.ofNat 64 i) =
    ((BitVec.ofNat 64 (bytes s).length) >>> (8 * i)).setWidth 8) ∧
  (∀ i, i < 16 → m.read (s.regs.rsi + 8#64 + BitVec.ofNat 64 i) = payloadByte s i)

private theorem byteAddress {p : BitVec 64} {i j : Nat} (hi : i < 24) (hj : j < 24) (h : i ≠ j) :
    p + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j := by
  intro same
  have he := congrArg BitVec.toNat ((BitVec.add_right_inj p).mp same)
  simp only [BitVec.toNat_ofNat] at he
  rw [Nat.mod_eq_of_lt (show i < 2^64 by omega), Nat.mod_eq_of_lt (show j < 2^64 by omega)] at he
  exact h he

private theorem buffer_shift (p : BitVec 64) (n : Nat) (i : Nat) :
    p + BitVec.ofNat 64 (n + i) = p + BitVec.ofNat 64 n + BitVec.ofNat 64 i := by
  simp only [BitVec.ofNat_add, BitVec.add_assoc]


private theorem read_word_outside (m : Mem) (p v a : Val) (outside : ¬ Region p 8 a) :
    (m.writeSize .q p v).read a = m.read a :=
  writeN_frame _ _ _ _ _ (fun i hi hit => outside ⟨i, hi, hit⟩)

private theorem read_bytes_outside (m : Mem) (p a : Val) (bs : List (BitVec 8))
    (outside : ¬ Region p bs.length a) : (writeBytes m p bs).read a = m.read a :=
  writeBytes_frame _ _ _ _ (fun i hi hit => outside ⟨i, hi, hit⟩)

private theorem read_written_byte (m : Mem) (base value : Val) (n i : Nat)
    (hi : i < n) (small : n ≤ 8) :
    (m.writeN base value n).read (base + BitVec.ofNat 64 i) = (value >>> (8 * i)).setWidth 8 := by
  induction n generalizing m base value i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      simp only [Nat.mul_zero, BitVec.ushiftRight_zero, BitVec.add_zero]
      unfold Mem.writeN
      rw [writeN_frame, Mem.read_write_same]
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
private theorem read8_writeBytes_inside (m : Mem) (p : BitVec 64) (bs : List (BitVec 8))
    (bound : bs.length ≤ 16) (i : Nat) (hi : i < bs.length) :
    (writeBytes m p bs).read (p + BitVec.ofNat 64 i) = bs[i] := by
  induction bs generalizing m p i with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero =>
      simp only [BitVec.add_zero, List.getElem_cons_zero, writeBytes]
      have tail : ¬ Region (p + 1#64) bs.length p := by
        rintro ⟨i, hi, eq⟩
        apply byteAddress (p := p) (i := 0) (j := 1 + i) (by omega) (by simp at bound; omega) (by omega)
        simpa [buffer_shift] using eq
      rw [read_bytes_outside _ _ _ _ tail, Mem.read_write_same]
    | succ i =>
      have success := ih (m.write p b) (p + 1#64) (by simp at bound; omega) i (by simpa using hi)
      simp only [List.getElem_cons_succ, writeBytes]
      rw [show i + 1 = 1 + i by omega, buffer_shift]
      exact success

private theorem output_length_bound (s : Cpu) : (bytes s).length ≤ 10 := by
  simpa [bytes] using Libp2p.VarintPut.reference_length_le (value s)

set_option maxHeartbeats 1000000 in
theorem resultMemory_output (s : Cpu) : Output s (resultMemory s) := by
  constructor
  · intro i hi
    let out := s.regs.rsi
    let clear := (s.mem.writeSize .q (out + 8) 0).writeSize .q (out + 16) 0
    let payload := writeBytes clear (out + 8) (bytes s)
    let size := BitVec.ofNat 64 (bytes s).length
    change (payload.writeN out size 8).read (out + BitVec.ofNat 64 i) = (size >>> (8 * i)).setWidth 8
    exact read_written_byte payload out size 8 i hi (by decide)
  · intro i hi
    let p := s.regs.rsi
    let clear := (s.mem.writeSize .q (p + 8#64) 0).writeSize .q (p + 16#64) 0
    have secondAddress : p + 16#64 = p + 8#64 + 8#64 := by rw [BitVec.add_assoc]; rfl
    have first : ¬ Region p 8 (p + 8#64 + BitVec.ofNat 64 i) := by
      rintro ⟨j, hj, eq⟩
      exact byteAddress (p := p) (i := 8 + i) (j := j) (by omega) (by omega) (by omega)
        ((buffer_shift p 8 i).trans eq)
    let size := BitVec.ofNat 64 (bytes s).length
    let a := p + 8#64 + BitVec.ofNat 64 i
    change ((writeBytes clear (p + 8#64) (bytes s)).writeSize .q p size).read a = payloadByte s i
    rw [read_word_outside (writeBytes clear (p + 8#64) (bytes s)) p size a first]
    by_cases encoded : i < (bytes s).length
    · have bound := output_length_bound s
      rw [read8_writeBytes_inside clear (p + 8#64) (bytes s) (by omega) i encoded]
      simp [payloadByte, List.getElem?_eq_getElem encoded]
    · have noData : ¬ Region (p + 8#64) (bytes s).length (p + 8#64 + BitVec.ofNat 64 i) := by
        rintro ⟨j, hj, eq⟩
        have bound := output_length_bound s
        exact byteAddress (p := p + 8#64) (i := i) (j := j) (by omega) (by omega) (by omega) eq
      rw [read_bytes_outside clear (p + 8#64) a (bytes s) noData]
      simp only [payloadByte, List.getElem?_eq_none (by omega : (bytes s).length ≤ i), Option.getD_none]
      by_cases firstHalf : i < 8
      · have noTail : ¬ Region (p + 8#64 + 8#64) 8 (p + 8#64 + BitVec.ofNat 64 i) := by
          rintro ⟨j, hj, eq⟩
          exact byteAddress (p := p + 8#64) (i := i) (j := 8 + j) (by omega) (by omega) (by omega)
            (eq.trans (buffer_shift (p + 8#64) 8 j).symm)
        rw [show clear = (s.mem.writeSize .q (p + 8#64) 0).writeSize .q (p + 8#64 + 8#64) 0 from congrArg (fun q => (s.mem.writeSize .q (p + 8#64) 0).writeSize .q q 0) secondAddress]
        rw [read_word_outside (s.mem.writeSize .q (p + 8#64) 0) (p + 8#64 + 8#64) 0 a noTail]
        simpa using read_written_byte s.mem (p + 8#64) 0 8 i firstHalf (by decide)
      · have eq := buffer_shift (p + 8#64) 8 (i - 8)
        have index : 8 + (i - 8) = i := by omega
        rw [index] at eq
        change clear.read (p + 8#64 + BitVec.ofNat 64 i) = 0
        have clearEq : clear = (s.mem.writeSize .q (p + 8#64) 0).writeSize .q (p + 8#64 + 8#64) 0 :=
          congrArg (fun q => (s.mem.writeSize .q (p + 8#64) 0).writeSize .q q 0) secondAddress
        rw [clearEq, eq]
        exact (read_written_byte (s.mem.writeSize .q (p + 8#64) 0) (p + 8#64 + 8#64) 0 8 (i - 8) (by omega) (by decide)).trans (by simp)

def ambient (s : Cpu) := (s.fsBase, s.gsBase, s.xmm, s.mxcsr, s.mmx)

theorem step_ambient (s : Cpu) (inst : Instr) (running : s.ms = none)
    (leaf : inst ∈ instructions) : ambient (step inst s) = ambient s := by
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at leaf
  rcases leaf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [ambient, step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
    Cpu.setRipChecked, Cpu.halt, Value.trunc, Ea.addr, Ea.offset, Regs.get, Regs.set]
  all_goals repeat' (first | split | simp_all)

/-- No fetched instruction changes ambient architectural resources. -/
theorem Replay.preserves_ambient {base stop : Val} {s t : Cpu} {events : List Observation}
    (run : Replay base stop s events t) (loaded : ImageLoaded base s.mem)
    (frame : ∀ e ∈ events, ∀ p n, e.write = some (p,n) →
      ∀ i < image.length, ∀ j < n, base + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j) :
    ambient t = ambient s := by
  induction run with
  | done => rfl
  | next running before fetched rest ih =>
    have leaf := fetch_member loaded fetched
    have next := step_image base _ _ loaded running leaf (frame _ List.mem_cons_self)
    have env := step_ambient _ _ running leaf
    exact (ih next (fun e member => frame e (List.mem_cons_of_mem _ member))).trans env

end Libp2p.VarintPut.X86_64
