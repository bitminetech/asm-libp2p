import Proofs.NoiseNonceX86_64

namespace Libp2p.NoiseNonce.X86_64

open X86
open Libp2p.VarintLength.X86_64 (RelatedPatch ReadEq StateEq Observation observe applyStateWrites
  observe_mem load_mem_change return_mem_change may_readN writeN_commute load_effect)

set_option linter.unusedSimpArgs false in
theorem neutral_mem (s : Cpu) (m : Mem) (inst : Instr) (running : s.ms = none)
    (leaf : inst ∈ instructions) (neutral : (observe s inst).read = none ∧ (observe s inst).write = none) :
    step inst {s with mem := m} = {step inst s with mem := m} := by
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at leaf
  rcases leaf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try simp [load, storeLow, storeHigh, ret, observe] at neutral
  all_goals simp [copyReg, shiftLeft, shiftRight, zero, step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
    Cpu.setRipChecked, Cpu.halt, Ea.offset, Flags.shiftCount]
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
  by_cases isLoad : inst = load
  · subst inst
    have input : m.readSize .q s.regs.rdi = s.mem.readSize .q s.regs.rdi := by
      apply may_readN
      intro j bound
      have obs : (observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi}), 3⟩).read = some (s.regs.rdi, 8) := by
        simp [observe, Ea.addr, Ea.offset, Regs.get]
      rw [memory, Mem.read_write_ne _ _ _ _ (noRead _ _ obs j bound)]
    unfold load
    rw [load_mem_change s m running input]
    have same := load_effect s running
    exact ⟨rfl, by change ReadEq m ((step ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi}), 3⟩ s).mem.write a b); rw [same.2.2.1]; exact memory⟩
  by_cases isRet : inst = ret
  · subst inst
    have slot : m.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
      apply may_readN
      intro j bound
      rw [memory, Mem.read_write_ne _ _ _ _ (noRead _ _ rfl j bound)]
    unfold ret
    rw [return_mem_change s m running slot]
    have same : (step ⟨.ret, 1⟩ s).mem = s.mem := by
      simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.readMem, Cpu.setReg, Regs.get, Cpu.halt]
      split <;> rfl
    exact ⟨rfl, by change ReadEq m ((step ⟨.ret, 1⟩ s).mem.write a b); rw [same]; exact memory⟩
  by_cases isStore : inst = storeLow
  · subst inst
    rw [storeLow_state s running, storeLow_state {s with mem := m} running]
    have obs : (observe s storeLow).write = some (s.regs.rsi, 8) := by
      simp [storeLow, observe, Ea.addr, Ea.offset, Regs.get]
    exact ⟨rfl, writeN_commute memory _ _ _ (noWrite _ _ obs)⟩
  by_cases isStore : inst = storeHigh
  · subst inst
    rw [storeHigh_state s running, storeHigh_state {s with mem := m} running]
    have obs : (observe s storeHigh).write = some (s.regs.rsi + 8, 8) := by
      simp [storeHigh, observe, Ea.addr, Ea.offset, Regs.get]
    exact ⟨rfl, writeN_commute memory _ _ _ (noWrite _ _ obs)⟩
  have neutral : (observe s inst).read = none ∧ (observe s inst).write = none := by
    simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at leaf
    rcases leaf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | contradiction
    | exact ⟨rfl, rfl⟩
  rw [neutral_mem s m inst running leaf neutral]
  have sameMem : (step inst s).mem = s.mem := by
    have h := congrArg Cpu.mem (neutral_mem s s.mem inst running leaf neutral)
    exact h
  exact ⟨rfl, by change ReadEq m ((step inst s).mem.write a b); rw [sameMem]; exact memory⟩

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
  | nil => exact ⟨t, run, VarintLength.X86_64.StateEq.refl t⟩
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
    have finalEq := VarintLength.X86_64.StateEq.trans (VarintLength.X86_64.StateEq.writes middleEq rest) same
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
        exact ⟨applyStateWrites s first, peers_before first (.done _), VarintLength.X86_64.StateEq.refl _⟩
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
        have finalEq := VarintLength.X86_64.StateEq.trans (VarintLength.X86_64.StateEq.writes middleEq later.flatten) scheduledEq
        refine ⟨scheduled, combined, ?_⟩
        simpa [List.flatten_cons, applyStateWrites_append] using finalEq

end Libp2p.NoiseNonce.X86_64
