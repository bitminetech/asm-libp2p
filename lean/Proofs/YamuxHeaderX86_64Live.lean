import Models.YamuxHeaderX86_64Live

set_option linter.unusedSimpArgs false

namespace Libp2p.YamuxHeader.X86_64
open X86

theorem writeN_outside (m : Mem) (p a : Val) (v : Val) (n : Nat)
    (outside : ∀ i, i < n → a ≠ p + BitVec.ofNat 64 i) :
    (m.writeN p v n).read a = m.read a := by
  induction n generalizing m p v with
  | zero => rfl
  | succ n ih =>
    rw [Mem.writeN, ih]
    · exact Mem.read_write_ne m p a (v.setWidth 8) (by simpa using outside 0 (by omega))
    · intro i hi
      have apart := outside (1+i) (by omega)
      simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using apart

/-- One pre-return instruction leaves the destination pointer and all bytes
    outside the 12-byte destination unchanged. -/
theorem step_frame (s : Cpu) (k : Nat) (bound : k < 13) (running : s.ms = none) :
    let t := step (instructions[k]?.getD ⟨.ret, 1⟩) s
    t.regs.r8 = s.regs.r8 ∧ ∀ a, (∀ i, i < 12 → a ≠ s.regs.r8 + BitVec.ofNat 64 i) →
      t.mem.read a = s.mem.read a := by
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨
      k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst k
  · have effect := load_r9_effect s running
    simp only [instructions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [effect.1, effect.2.2.1]
    simp
  · have effect := load_r10_effect s running
    simp only [instructions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [effect.1, effect.2.2.1]
    simp
  · have effect := load_r11_effect s running
    simp only [instructions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [effect.1, effect.2.2.1]
    simp
  · have effect := load_rcx_effect s running
    simp only [instructions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [effect.1, effect.2.2.1]
    simp
  · have effect := store_version_effect s running
    simp only [instructions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [effect.2.2.1, effect.1]
    refine ⟨rfl, ?_⟩
    intro a outside
    apply writeN_outside
    intro i hi
    have apart := outside (0 + i) (by simp [Mem.writeSize, Size.bytes] at hi; omega)
    simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using apart
  · have effect := store_type_effect s running
    simp only [instructions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [effect.2.2.1, effect.1]
    refine ⟨rfl, ?_⟩
    intro a outside
    apply writeN_outside
    intro i hi
    have apart := outside (1 + i) (by simp [Mem.writeSize, Size.bytes] at hi; omega)
    simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using apart
  · have effect := rotate_flags_effect s running
    simp only [instructions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [effect.1, effect.2.2.1]
    simp
  · have effect := store_flags_effect s running
    simp only [instructions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [effect.2.2.1, effect.1]
    refine ⟨rfl, ?_⟩
    intro a outside
    apply writeN_outside
    intro i hi
    have apart := outside (2 + i) (by simp [Mem.writeSize, Size.bytes] at hi; omega)
    simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using apart
  · have effect := bswap_id_effect s running
    simp only [instructions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [effect.1, effect.2.2.1]
    simp
  · have effect := store_id_effect s running
    simp only [instructions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [effect.2.2.1, effect.1]
    refine ⟨rfl, ?_⟩
    intro a outside
    apply writeN_outside
    intro i hi
    have apart := outside (4 + i) (by simp [Mem.writeSize, Size.bytes] at hi; omega)
    simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using apart
  · have effect := bswap_length_effect s running
    simp only [instructions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [effect.1, effect.2.2.1]
    simp
  · have effect := store_length_effect s running
    simp only [instructions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [effect.2.2.1, effect.1]
    refine ⟨rfl, ?_⟩
    intro a outside
    apply writeN_outside
    intro i hi
    have apart := outside (8 + i) (by simp [Mem.writeSize, Size.bytes] at hi; omega)
    simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using apart
  · have effect := zero_effect s running
    simp only [instructions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [effect.1, effect.2.2.1]
    simp

theorem prefix_frame {base : Val} {s : Cpu} (running : s.ms = none) (pc : s.rip = base)
    (k : Nat) (bound : k < 14) :
    (executePrefix s k).regs.r8 = s.regs.r8 ∧ ∀ a,
      (∀ i, i < 12 → a ≠ s.regs.r8 + BitVec.ofNat 64 i) →
      (executePrefix s k).mem.read a = s.mem.read a := by
  induction k with
  | zero => exact ⟨rfl, fun _ _ => rfl⟩
  | succ k ih =>
    have prior := ih (by omega)
    have runningK := (all_ready running pc k (by omega)).1
    have current := step_frame (executePrefix s k) k (by omega) runningK
    simp only [executePrefix]
    refine ⟨current.1.trans prior.1, ?_⟩
    intro a outside
    have before : ∀ i, i < 12 → a ≠ (executePrefix s k).regs.r8 + BitVec.ofNat 64 i := by
      simpa [prior.1] using outside
    exact (current.2 a before).trans (prior.2 a outside)

theorem site_bounds (site : Fin 14) (j : Nat) (inside : j < instructions[site.val]!.len) :
    offsets[site.val]! + j < image.length := by
  obtain ⟨i, bound⟩ := site
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst i <;>
    simp [instructions, offsets, image] at inside ⊢ <;> omega

theorem prefix_image {base : Val} {s : Cpu} (running : s.ms = none) (pc : s.rip = base)
    (loaded : ImageLoaded base s.mem)
    (apart : ∀ i, i < 12 → ∀ j, j < image.length →
      s.regs.r8 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j)
    (k : Nat) (bound : k < 14) : ImageLoaded base (executePrefix s k).mem := by
  intro site
  have frame := (prefix_frame running pc k bound).2
  have bytes : codeBytes (executePrefix s k).mem (sitePC base site) instructions[site.val]!.len =
      codeBytes s.mem (sitePC base site) instructions[site.val]!.len := by
    unfold codeBytes
    apply List.map_congr_left
    intro j member
    have inside : j < instructions[site.val]!.len := by simpa using member
    have codeBound := site_bounds site j inside
    have outside : ∀ i, i < 12 → sitePC base site + BitVec.ofNat 64 j ≠
        s.regs.r8 + BitVec.ofNat 64 i := by
      intro i hi equal
      apply apart i hi (offsets[site.val]! + j) codeBound
      have e := equal.symm
      change s.regs.r8 + BitVec.ofNat 64 i =
        (base + BitVec.ofNat 64 offsets[site.val]!) + BitVec.ofNat 64 j at e
      simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using e
    rw [frame _ outside]
  exact bytes.trans (loaded site)

/-- Retire instructions fetched from the current byte memory at each boundary. -/
inductive LiveRetires (base : Val) : Nat → Cpu → Cpu → Prop
  | zero (s : Cpu) : LiveRetires base 0 s s
  | next {n : Nat} {s t : Cpu} (inst : Instr) :
      LiveRetires base n s t → t.ms = none → liveFetch base t = some inst →
      LiveRetires base (n + 1) s (step inst t)

theorem live_prefix {base : Val} {s : Cpu} (running : s.ms = none) (pc : s.rip = base)
    (loaded : ImageLoaded base s.mem)
    (apart : ∀ i, i < 12 → ∀ j, j < image.length →
      s.regs.r8 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j)
    (n : Nat) (bound : n ≤ 14) : LiveRetires base n s (executePrefix s n) := by
  induction n with
  | zero => exact LiveRetires.zero s
  | succ n ih =>
    have b : n < 14 := by omega
    let site : Fin 14 := ⟨n, b⟩
    have ready := all_ready running pc n b
    have imageLoaded := prefix_image running pc loaded apart n b
    have pcSite : (executePrefix s n).rip = sitePC base site := by
      simpa [sitePC, site, offsets] using ready.2
    have fetched := liveFetch_site site imageLoaded pcSite
    have retired := LiveRetires.next (instructionAt site) (ih (by omega)) ready.1 fetched
    have hi : n < instructions.length := by simpa [instructions] using b
    simpa only [executePrefix, instructionAt, site, List.getElem?_eq_getElem hi,
      Option.getD_some, getElem!_pos instructions n hi] using retired

/-- Live byte-memory replay refines the EthLib adapter; decoder mapping and
platform execute permissions are external trust boundaries. -/
theorem live_invocation_refines {base : Val} {s : Cpu}
    (running : s.ms = none) (pc : s.rip = base)
    (loaded : ImageLoaded base s.mem)
    (codeApart : ∀ i, i < 12 → ∀ j, j < image.length →
      s.regs.r8 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j)
    (stackApart : ∀ i, i < 8 → ∀ j, j < 12 →
      s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.r8 + BitVec.ofNat 64 j)
    (target : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    ∃ t, LiveRetires base 14 s t ∧
    t.regs.rax = 0 ∧ t.regs.rsp = s.regs.rsp + 8 ∧
    t.rip = s.mem.readSize .q s.regs.rsp ∧ t.ms = none ∧
    t.mem = writeBytes s.mem s.regs.r8
      ((fromWords (UInt64.ofBitVec (s.mem.readSize .q s.regs.rdi))
        (UInt64.ofBitVec (s.mem.readSize .q s.regs.rsi))
        (UInt64.ofBitVec (s.mem.readSize .q s.regs.rdx))
        (UInt64.ofBitVec (s.mem.readSize .q s.regs.rcx))).map UInt8.toBitVec) := by
  refine ⟨executeCall s, ?_, invocation_refines_disjoint s running stackApart target⟩
  simpa only [executePrefix_complete] using live_prefix running pc loaded codeApart 14 (by omega)

/-- The same live execution preserves the modeled callee-saved registers and
all memory outside the output buffer. -/
theorem live_invocation_frame {base : Val} {s : Cpu}
    (running : s.ms = none) (pc : s.rip = base)
    (loaded : ImageLoaded base s.mem)
    (codeApart : ∀ i, i < 12 → ∀ j, j < image.length →
      s.regs.r8 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j)
    (stackApart : ∀ i, i < 8 → ∀ j, j < 12 →
      s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.r8 + BitVec.ofNat 64 j)
    (target : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    ∃ t, LiveRetires base 14 s t ∧
      t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧
      t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 ∧
      t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15 ∧
      t.regs.rdi = s.regs.rdi ∧ t.regs.rsi = s.regs.rsi ∧
      ∀ a, (∀ i, i < 12 → a ≠ s.regs.r8 + BitVec.ofNat 64 i) →
        t.mem.read a = s.mem.read a := by
  have valid : canonical ((outputMemory s).readSize .q s.regs.rsp) = true := by
    rw [outputMemory_return_address s running stackApart]
    exact target
  refine ⟨executeCall s, ?_, ?_⟩
  · simpa only [executePrefix_complete] using live_prefix running pc loaded codeApart 14 (by omega)
  · have regs := executeCall_callee_saved s running valid
    refine ⟨regs.1, regs.2.1, regs.2.2.1, regs.2.2.2.1, regs.2.2.2.2.1,
      regs.2.2.2.2.2.1, regs.2.2.2.2.2.2.1, regs.2.2.2.2.2.2.2, ?_⟩
    intro a outside
    have h := indexed_memory_frame a running pc valid outside
    simpa only [executeCall_runP running pc] using h

/-- The fetch-and-step relation is deterministic for a fixed code base. -/
theorem live_retires_deterministic {base : Val} {n : Nat} {s t u : Cpu}
    (h : LiveRetires base n s t) (h' : LiveRetires base n s u) : t = u := by
  induction h generalizing u with
  | zero => cases h'; rfl
  | @next n s t inst prior running fetched ih =>
    cases h' with
    | next inst' prior' running' fetched' =>
      have same := ih prior'
      subst same
      have eqInst : inst = inst' := Option.some.inj (fetched.symm.trans fetched')
      subst eqInst
      rfl

/-- Every 14-step live execution has the EthLib result. -/
theorem every_live_invocation_refines {base : Val} {s t : Cpu}
    (running : s.ms = none) (pc : s.rip = base)
    (loaded : ImageLoaded base s.mem)
    (codeApart : ∀ i, i < 12 → ∀ j, j < image.length →
      s.regs.r8 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j)
    (stackApart : ∀ i, i < 8 → ∀ j, j < 12 →
      s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.r8 + BitVec.ofNat 64 j)
    (target : canonical (s.mem.readSize .q s.regs.rsp) = true)
    (retired : LiveRetires base 14 s t) :
    t.regs.rax = 0 ∧ t.regs.rsp = s.regs.rsp + 8 ∧
    t.rip = s.mem.readSize .q s.regs.rsp ∧ t.ms = none ∧
    t.mem = writeBytes s.mem s.regs.r8
      ((fromWords (UInt64.ofBitVec (s.mem.readSize .q s.regs.rdi))
        (UInt64.ofBitVec (s.mem.readSize .q s.regs.rsi))
        (UInt64.ofBitVec (s.mem.readSize .q s.regs.rdx))
        (UInt64.ofBitVec (s.mem.readSize .q s.regs.rcx))).map UInt8.toBitVec) := by
  obtain ⟨u, execution, result⟩ := live_invocation_refines running pc loaded codeApart stackApart target
  have eq := live_retires_deterministic retired execution
  simpa [eq] using result

/-- Pre-return steps preserve the public base pointers and return stack pointer. -/
theorem step_public_registers (s : Cpu) (k : Nat) (bound : k < 13) (running : s.ms = none) :
    let t := step (instructions[k]?.getD ⟨.ret, 1⟩) s
    t.regs.rdi = s.regs.rdi ∧ t.regs.rsi = s.regs.rsi ∧
    t.regs.rdx = s.regs.rdx ∧ t.regs.r8 = s.regs.r8 ∧ t.regs.rsp = s.regs.rsp := by
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨
      k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst k
  · have effect := load_r9_effect s running
    simp only [instructions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [effect.1]
    simp
  · have effect := load_r10_effect s running
    simp only [instructions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [effect.1]
    simp
  · have effect := load_r11_effect s running
    simp only [instructions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [effect.1]
    simp
  · have effect := load_rcx_effect s running
    simp only [instructions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [effect.1]
    simp
  · have effect := store_version_effect s running
    simp only [instructions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [effect.2.2.1]
    simp
  · have effect := store_type_effect s running
    simp only [instructions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [effect.2.2.1]
    simp
  · have effect := rotate_flags_effect s running
    simp only [instructions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [effect.1]
    simp
  · have effect := store_flags_effect s running
    simp only [instructions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [effect.2.2.1]
    simp
  · have effect := bswap_id_effect s running
    simp only [instructions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [effect.1]
    simp
  · have effect := store_id_effect s running
    simp only [instructions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [effect.2.2.1]
    simp
  · have effect := bswap_length_effect s running
    simp only [instructions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [effect.1]
    simp
  · have effect := store_length_effect s running
    simp only [instructions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [effect.2.2.1]
    simp
  · have effect := zero_effect s running
    simp only [instructions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [effect.1]
    simp

theorem prefix_public_registers {base : Val} {s : Cpu} (running : s.ms = none)
    (pc : s.rip = base) (k : Nat) (bound : k < 14) :
    let t := executePrefix s k
    t.regs.rdi = s.regs.rdi ∧ t.regs.rsi = s.regs.rsi ∧
    t.regs.rdx = s.regs.rdx ∧ t.regs.r8 = s.regs.r8 ∧ t.regs.rsp = s.regs.rsp := by
  induction k with
  | zero => simp [executePrefix]
  | succ k ih =>
    have prior := ih (by omega)
    have current := step_public_registers (executePrefix s k) k (by omega)
      ((all_ready running pc k (by omega)).1)
    simp only [executePrefix]
    exact ⟨current.1.trans prior.1, current.2.1.trans prior.2.1,
      current.2.2.1.trans prior.2.2.1, current.2.2.2.1.trans prior.2.2.2.1,
      current.2.2.2.2.trans prior.2.2.2.2⟩

theorem fourth_input_pointer {base : Val} {s : Cpu} (running : s.ms = none)
    (pc : s.rip = base) : (executePrefix s 3).regs.rcx = s.regs.rcx := by
  have h0 := (load_r9_effect s running).1
  have h1 := (load_r10_effect (executePrefix s 1) ((all_ready running pc 1 (by omega)).1)).1
  have h2 := (load_r11_effect (executePrefix s 2) ((all_ready running pc 2 (by omega)).1)).1
  have e1 : (executePrefix s 1).regs.rcx = s.regs.rcx := by
    change (step ⟨.mov .q (.reg .r9) (.mem { base := some .rdi }), 3⟩ s).regs.rcx = s.regs.rcx
    rw [h0]
  have e2 : (executePrefix s 2).regs.rcx = (executePrefix s 1).regs.rcx := by
    change (step ⟨.mov .q (.reg .r10) (.mem { base := some .rsi }), 3⟩ (executePrefix s 1)).regs.rcx = _
    rw [h1]
  have e3 : (executePrefix s 3).regs.rcx = (executePrefix s 2).regs.rcx := by
    change (step ⟨.mov .q (.reg .r11) (.mem { base := some .rdx }), 3⟩ (executePrefix s 2)).regs.rcx = _
    rw [h2]
  exact e3.trans (e2.trans e1)

/-- Data accesses extracted from the candidate instruction operands. The
underlying x86 model has total memory and does not provide a native trace. -/
def operandAccess (write : Bool) (size : Size) (s : Cpu) (nextRip : Val) : Operand → List (Bool × Val × Nat)
  | .mem ea => [(write, ea.addr s nextRip, size.bytes)]
  | _ => []

def candidateDataAccess (inst : Instr) (s : Cpu) : List (Bool × Val × Nat) :=
  match inst.op with
  | .mov size dst src => operandAccess false size s (s.rip + BitVec.ofNat 64 inst.len) src ++
      operandAccess true size s (s.rip + BitVec.ofNat 64 inst.len) dst
  | .ret => [(false, s.regs.rsp, 8)]
  | _ => []

def expectedDataAccess (s : Cpu) : Nat → List (Bool × Val × Nat)
  | 0 => [(false, s.regs.rdi, 8)]
  | 1 => [(false, s.regs.rsi, 8)]
  | 2 => [(false, s.regs.rdx, 8)]
  | 3 => [(false, s.regs.rcx, 8)]
  | 4 => [(true, s.regs.r8, 1)]
  | 5 => [(true, s.regs.r8 + 1, 1)]
  | 7 => [(true, s.regs.r8 + 2, 2)]
  | 9 => [(true, s.regs.r8 + 4, 4)]
  | 11 => [(true, s.regs.r8 + 8, 4)]
  | 13 => [(false, s.regs.rsp, 8)]
  | _ => []

theorem candidate_data_addresses {base : Val} {s : Cpu} (running : s.ms = none)
    (pc : s.rip = base) (k : Nat) (bound : k < 14) :
    candidateDataAccess (instructions[k]?.getD ⟨.ret, 1⟩) (executePrefix s k) =
      expectedDataAccess s k := by
  have regs := prefix_public_registers running pc k bound
  have fourth := fourth_input_pointer running pc
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨
      k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst k <;>
    simp [candidateDataAccess, operandAccess, expectedDataAccess, instructions, Ea.addr, Ea.offset,
      Cpu.getReg, Regs.get, Size.bytes, regs.1, regs.2.1, regs.2.2.1, regs.2.2.2.1,
      regs.2.2.2.2, fourth]

/-- The candidate operand-based access observations depend only on public
pointer registers. This is not a native hardware trace or a timing claim. -/
theorem candidate_data_addresses_public {base : Val} {s t : Cpu}
    (runS : s.ms = none) (pcS : s.rip = base)
    (runT : t.ms = none) (pcT : t.rip = base)
    (di : s.regs.rdi = t.regs.rdi) (si : s.regs.rsi = t.regs.rsi)
    (dx : s.regs.rdx = t.regs.rdx) (cx : s.regs.rcx = t.regs.rcx)
    (out : s.regs.r8 = t.regs.r8) (sp : s.regs.rsp = t.regs.rsp)
    (k : Nat) (bound : k < 14) :
    candidateDataAccess (instructions[k]?.getD ⟨.ret, 1⟩) (executePrefix s k) =
      candidateDataAccess (instructions[k]?.getD ⟨.ret, 1⟩) (executePrefix t k) := by
  rw [candidate_data_addresses runS pcS k bound, candidate_data_addresses runT pcT k bound]
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨
      k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst k <;>
    simp [expectedDataAccess, di, si, dx, cx, out, sp]

/-- At every fetched boundary, the modeled instruction address depends only
on the public code base, even when the input values differ. This statement
covers control flow; data-access traces require a separate model. -/
theorem public_instruction_addresses {base : Val} {s t : Cpu}
    (runS : s.ms = none) (pcS : s.rip = base)
    (runT : t.ms = none) (pcT : t.rip = base)
    (k : Nat) (bound : k < 14) :
    (executePrefix s k).rip = (executePrefix t k).rip := by
  rw [(all_ready runS pcS k bound).2, (all_ready runT pcT k bound).2]

end Libp2p.YamuxHeader.X86_64
