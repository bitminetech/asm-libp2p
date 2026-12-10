import Proofs.ShellPollSetARM64

namespace Libp2p.ShellPollSet.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (patchState applyStateWrites applyStateWrites_append
  write8_allPerm write64_commute_patch write8_commute)

set_option linter.unusedSimpArgs false in
private theorem readSized_patch (m : Memory) (p address : BitVec 64) (byte : BitVec 8)
    (width : MemWidth) (apart : ∀ i : Fin width.bytes, p + BitVec.ofNat 64 i.val ≠ address) :
    (m.write8 address byte).readSized width false p = m.readSized width false p ∧
      (m.write8 address byte).canRead p width.bytes = m.canRead p width.bytes := by
  cases width
  · have h0 : (m.write8 address byte).cells (p + 0#64) = m.cells (p + 0#64) :=
      outside_write8 _ _ _ _ (apart 0)
    simp only [BitVec.add_zero, BitVec.add_assoc] at h0
    simp [Memory.readSized, Memory.read64, Memory.read32, Memory.read16, Memory.read8,
      Memory.canRead, write8_allPerm, Memory.allNoLazyFree, Memory.isLazyFree, BitVec.add_assoc,
      h0]
  · have h0 : (m.write8 address byte).cells (p + 0#64) = m.cells (p + 0#64) :=
      outside_write8 _ _ _ _ (apart 0)
    have h1 : (m.write8 address byte).cells (p + 1#64) = m.cells (p + 1#64) :=
      outside_write8 _ _ _ _ (apart 1)
    simp only [BitVec.add_zero, BitVec.add_assoc] at h0 h1
    simp [Memory.readSized, Memory.read64, Memory.read32, Memory.read16, Memory.read8,
      Memory.canRead, write8_allPerm, Memory.allNoLazyFree, Memory.isLazyFree, BitVec.add_assoc,
      h0, h1]
  · have h0 : (m.write8 address byte).cells (p + 0#64) = m.cells (p + 0#64) :=
      outside_write8 _ _ _ _ (apart 0)
    have h1 : (m.write8 address byte).cells (p + 1#64) = m.cells (p + 1#64) :=
      outside_write8 _ _ _ _ (apart 1)
    have h2 : (m.write8 address byte).cells (p + 2#64) = m.cells (p + 2#64) :=
      outside_write8 _ _ _ _ (apart 2)
    have h3 : (m.write8 address byte).cells (p + 3#64) = m.cells (p + 3#64) :=
      outside_write8 _ _ _ _ (apart 3)
    simp only [BitVec.add_zero, BitVec.add_assoc] at h0 h1 h2 h3
    simp [Memory.readSized, Memory.read64, Memory.read32, Memory.read16, Memory.read8,
      Memory.canRead, write8_allPerm, Memory.allNoLazyFree, Memory.isLazyFree, BitVec.add_assoc,
      h0, h1, h2, h3]
  · have h0 : (m.write8 address byte).cells (p + 0#64) = m.cells (p + 0#64) :=
      outside_write8 _ _ _ _ (apart 0)
    have h1 : (m.write8 address byte).cells (p + 1#64) = m.cells (p + 1#64) :=
      outside_write8 _ _ _ _ (apart 1)
    have h2 : (m.write8 address byte).cells (p + 2#64) = m.cells (p + 2#64) :=
      outside_write8 _ _ _ _ (apart 2)
    have h3 : (m.write8 address byte).cells (p + 3#64) = m.cells (p + 3#64) :=
      outside_write8 _ _ _ _ (apart 3)
    have h4 : (m.write8 address byte).cells (p + 4#64) = m.cells (p + 4#64) :=
      outside_write8 _ _ _ _ (apart 4)
    have h5 : (m.write8 address byte).cells (p + 5#64) = m.cells (p + 5#64) :=
      outside_write8 _ _ _ _ (apart 5)
    have h6 : (m.write8 address byte).cells (p + 6#64) = m.cells (p + 6#64) :=
      outside_write8 _ _ _ _ (apart 6)
    have h7 : (m.write8 address byte).cells (p + 7#64) = m.cells (p + 7#64) :=
      outside_write8 _ _ _ _ (apart 7)
    simp only [BitVec.add_zero, BitVec.add_assoc] at h0 h1 h2 h3 h4 h5 h6 h7
    simp [Memory.readSized, Memory.read64, Memory.read32, Memory.read16, Memory.read8,
      Memory.canRead, write8_allPerm, Memory.allNoLazyFree, Memory.isLazyFree, BitVec.add_assoc,
      h0, h1, h2, h3, h4, h5, h6, h7]

set_option linter.unusedSimpArgs false in
private theorem writeSized_patch (m : Memory) (p address : BitVec 64) (value : BitVec 64)
    (byte : BitVec 8) (width : MemWidth)
    (apart : ∀ i : Fin width.bytes, address ≠ p + BitVec.ofNat 64 i.val) :
    (m.write8 address byte).writeSized width p value = (m.writeSized width p value).write8 address byte := by
  cases width
  · exact write8_commute _ _ _ _ _ (by simpa using apart 0)
  · have h0 : address ≠ p + 0#64 := apart 0
    have h1 : address ≠ p + 1#64 := apart 1
    simp only [Memory.writeSized, Memory.write16, write8_commute _ _ _ _ _ h0, write8_commute _ _ _ _ _ h1]
  · have h0 : address ≠ p + 0#64 := apart 0
    have h1 : address ≠ p + 1#64 := apart 1
    have h2 : address ≠ p + 2#64 := apart 2
    have h3 : address ≠ p + 3#64 := apart 3
    simp only [Memory.writeSized, Memory.write32, write8_commute _ _ _ _ _ h0,
      write8_commute _ _ _ _ _ h1, write8_commute _ _ _ _ _ h2, write8_commute _ _ _ _ _ h3]
  · exact write64_commute_patch _ _ _ _ _ apart

set_option linter.unusedSimpArgs false in
private theorem eval_patch_load (layout : Layout) (base : BitVec 64) (s : State)
    (r : Reg) (resultWidth : RegWidth) (width : MemWidth) (pointer : Reg) (offset : BitVec 64)
    (address : BitVec 64) (byte : BitVec 8) (notStack : pointer ≠ .sp)
    (apart : ∀ i : Fin width.bytes, s.readReg64 pointer + offset + BitVec.ofNat 64 i.val ≠ address) :
    let inst := Instr.ldr resultWidth width false r (.Offset pointer offset)
    (program layout base).evalInst inst (patchState s address byte) =
      patchState ((program layout base).evalInst inst s) address byte ∧
    accessGranted (patchState s address byte) inst = accessGranted s inst := by
  have same := readSized_patch s.mem (s.readReg64 pointer + offset) address byte width apart
  have aligned (t : State) : checkRegSPAligned t pointer = true := by
    cases pointer <;> simp_all [checkRegSPAligned]
  constructor
  · simp only [Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, AddrMode.baseReg, aligned,
      if_false, Bool.not_true, evalAddrMode, patchState, State.setMem]
    change (if !(s.mem.write8 address byte).canRead (s.readReg64 pointer + offset) width.bytes then _ else _) = _
    rw [same.2]
    split
    · rfl
    · change ((s.setMem (s.mem.write8 address byte)).writeReg resultWidth r
        ((s.mem.write8 address byte).readSized width false (s.readReg64 pointer + offset))).advancePC = _
      rw [same.1]
      cases resultWidth <;> cases r <;> rfl
  · exact propext (by change ((s.mem.write8 address byte).canRead (s.readReg64 pointer + offset) _ = true ↔
      s.mem.canRead (s.readReg64 pointer + offset) _ = true); rw [same.2])

set_option linter.unusedSimpArgs false in
private theorem eval_patch_store (layout : Layout) (base : BitVec 64) (s : State)
    (r : Reg) (width : MemWidth) (pointer : Reg) (offset : BitVec 64)
    (address : BitVec 64) (byte : BitVec 8) (notStack : pointer ≠ .sp)
    (apart : ∀ i : Fin width.bytes, address ≠ s.readReg64 pointer + offset + BitVec.ofNat 64 i.val) :
    let inst := Instr.str width r (.Offset pointer offset)
    (program layout base).evalInst inst (patchState s address byte) =
      patchState ((program layout base).evalInst inst s) address byte ∧
    accessGranted (patchState s address byte) inst = accessGranted s inst := by
  have perm : (s.mem.write8 address byte).canWrite (s.readReg64 pointer + offset) width.bytes =
      s.mem.canWrite (s.readReg64 pointer + offset) width.bytes := by
    simp only [Memory.canWrite, write8_allPerm]
  have aligned (t : State) : checkRegSPAligned t pointer = true := by
    cases pointer <;> simp_all [checkRegSPAligned]
  constructor
  · simp only [Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, AddrMode.baseReg, aligned,
      if_false, Bool.not_true, evalAddrMode, patchState, State.setMem]
    change (if !(s.mem.write8 address byte).canWrite (s.readReg64 pointer + offset) width.bytes then _ else _) = _
    rw [perm]
    split
    · rfl
    · change (s.setMem ((s.mem.write8 address byte).writeSized width (s.readReg64 pointer + offset)
        (s.readReg64 r))).advancePC = _
      rw [writeSized_patch _ _ _ _ _ _ apart]
      rfl
  · exact propext (by change ((s.mem.write8 address byte).canWrite (s.readReg64 pointer + offset) _ = true ↔
      s.mem.canWrite (s.readReg64 pointer + offset) _ = true); rw [perm])

set_option linter.unusedSimpArgs false in
private theorem instruction_patch (layout : Layout) (base : BitVec 64) (s : State)
    (a : BitVec 64) (b : BitVec 8) (inst : Instr)
    (leaf : inst ∈ instructions layout) (grant : accessGranted s inst)
    (apart : ∀ p n, (observe s inst).2 = some (p, n) → ∀ i : Fin n, p + BitVec.ofNat 64 i.val ≠ a) :
    (program layout base).evalInst inst (patchState s a b) =
      patchState ((program layout base).evalInst inst s) a b ∧
    accessGranted (patchState s a b) inst ∧ observe (patchState s a b) inst = observe s inst := by
  have load (r : Reg) (rw : RegWidth) (mw : MemWidth) (p : Reg) (off : BitVec 64)
      (known : inst = .ldr rw mw false r (.Offset p off)) (notStack : p ≠ .sp) :
      (program layout base).evalInst inst (patchState s a b) =
        patchState ((program layout base).evalInst inst s) a b ∧
      accessGranted (patchState s a b) inst ∧ observe (patchState s a b) inst = observe s inst := by
    subst inst
    have step := eval_patch_load layout base s r rw mw p off a b notStack
      (apart _ _ rfl)
    exact ⟨step.1, Eq.mpr step.2 grant, rfl⟩
  have store (r : Reg) (mw : MemWidth) (p : Reg) (off : BitVec 64)
      (known : inst = .str mw r (.Offset p off)) (notStack : p ≠ .sp) :
      (program layout base).evalInst inst (patchState s a b) =
        patchState ((program layout base).evalInst inst s) a b ∧
      accessGranted (patchState s a b) inst ∧ observe (patchState s a b) inst = observe s inst := by
    subst inst
    have step := eval_patch_store layout base s r mw p off a b notStack
      (fun i eq => apart _ _ rfl i eq.symm)
    exact ⟨step.1, Eq.mpr step.2 grant, rfl⟩
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at leaf
  rcases leaf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact load _ _ _ _ _ rfl (by decide) | exact store _ _ _ _ rfl (by decide) | exact ⟨rfl, trivial, rfl⟩

private theorem fetch_patch (p : Program) (s : State) (a : BitVec 64) (b : BitVec 8)
    (stable : ∀ j : Fin 4, s.pc + BitVec.ofNat 64 j.val ≠ a) :
    p.fetchMem (patchState s a b).mem (patchState s a b).pc =
      p.fetchMem s.mem s.pc := by
  have cell (j : Fin 4) : (s.mem.write8 a b).cells (s.pc + BitVec.ofNat 64 j.val) =
      s.mem.cells (s.pc + BitVec.ofNat 64 j.val) := by simp [Memory.write8, stable j]
  have h0 := cell 0
  have h1 := cell 1
  have h2 := cell 2
  have h3 := cell 3
  change (s.mem.write8 a b).cells (s.pc + 0#64) = s.mem.cells (s.pc + 0#64) at h0
  change (s.mem.write8 a b).cells (s.pc + 1#64) = s.mem.cells (s.pc + 1#64) at h1
  change (s.mem.write8 a b).cells (s.pc + 2#64) = s.mem.cells (s.pc + 2#64) at h2
  change (s.mem.write8 a b).cells (s.pc + 3#64) = s.mem.cells (s.pc + 3#64) at h3
  change p.fetchMem (s.mem.write8 a b) s.pc = _
  simp only [Program.fetchMem, Memory.canExec, write8_allPerm, Memory.read32, Memory.read8,
    h0, h1, h2, h3]

section
attribute [local irreducible] Program.evalInst program

private theorem patched_exec (layout : Layout) (base : BitVec 64) (s : State)
    (a : BitVec 64) (b : BitVec 8) (i : Instr)
    (running : s.status = .Running) (fetched : (program layout base).fetchMem s.mem s.pc = some i)
    (leaf : i ∈ instructions layout) (grant : accessGranted s i)
    (code : ∀ j : Fin 4, s.pc + BitVec.ofNat 64 j.val ≠ a)
    (data : ∀ p n, (observe s i).2 = some (p, n) → ∀ j : Fin n, p + BitVec.ofNat 64 j.val ≠ a) :
    ObservedStep layout (program layout base) (patchState s a b)
      (patchState ((program layout base).evalInst i s) a b) (observe s i) := by
  obtain ⟨commute, allowed, eventSame⟩ := instruction_patch layout base s a b i leaf grant data
  rw [← commute, ← eventSame]
  have live : (patchState s a b).status = .Running := running
  exact @ObservedStep.exec layout (program layout base) (patchState s a b) i
    live ((fetch_patch (program layout base) s a b code).trans fetched) leaf allowed

theorem observed_patch {layout : Layout} {base : BitVec 64} {s t : State} {event : Access}
    (step : ObservedStep layout (program layout base) s t event) (a : BitVec 64) (b : BitVec 8)
    (code : ∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ a)
    (data : ∀ p n, event.2 = some (p, n) → ∀ i : Fin n, p + BitVec.ofNat 64 i.val ≠ a) :
    ObservedStep layout (program layout base) (patchState s a b) (patchState t a b) event := by
  cases step with
  | @exec inst running fetched leaf grant =>
    exact patched_exec layout base s a b inst running fetched leaf grant code data

end

theorem retires_patch {layout : Layout} {base : BitVec 64} {s t : State} {trace : List Access}
    (run : Retires layout (program layout base) trace s t) (a : BitVec 64) (b : BitVec 8)
    (code : ∀ event ∈ trace, ∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ a)
    (data : ∀ event ∈ trace, ∀ p n, event.2 = some (p, n) → ∀ i : Fin n, p + BitVec.ofNat 64 i.val ≠ a) :
    Retires layout (program layout base) trace (patchState s a b) (patchState t a b) := by
  induction run with
  | done => exact .done _
  | next one rest ih =>
    exact .next (observed_patch one a b (code _ (by simp)) (data _ (by simp)))
      (ih (fun event member => code event (by simp [member]))
        (fun event member => data event (by simp [member])))

theorem retires_patches {layout : Layout} {base : BitVec 64} {s t : State} {events : List Access}
    (run : Retires layout (program layout base) events s t) (writes : List (BitVec 64 × BitVec 8))
    (code : ∀ w ∈ writes, ∀ event ∈ events, ∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ w.1)
    (data : ∀ w ∈ writes, ∀ event ∈ events, ∀ p n, event.2 = some (p, n) → ∀ i : Fin n, p + BitVec.ofNat 64 i.val ≠ w.1) :
    Retires layout (program layout base) events (applyStateWrites s writes) (applyStateWrites t writes) := by
  induction writes generalizing s t with
  | nil => exact run
  | cons w tail ih =>
    change Retires layout (program layout base) events (applyStateWrites (patchState s w.1 w.2) tail)
      (applyStateWrites (patchState t w.1 w.2) tail)
    apply ih (retires_patch run w.1 w.2 (code w (by simp)) (data w (by simp)))
    · intro z member; exact code z (by simp [member])
    · intro z member; exact data z (by simp [member])

theorem peers_before {layout : Layout} {base : BitVec 64} {s t : State} {events : List Access}
    (writes : List (BitVec 64 × BitVec 8))
    (code : ∀ w ∈ writes, ∀ event ∈ events, ∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ w.1)
    (data : ∀ w ∈ writes, ∀ event ∈ events, ∀ p n, event.2 = some (p, n) → ∀ i : Fin n, p + BitVec.ofNat 64 i.val ≠ w.1)
    (run : Interleaves layout (program layout base) events (applyStateWrites s writes) t) :
    Interleaves layout (program layout base) events s t := by
  induction writes generalizing s with
  | nil => exact run
  | cons w tail ih =>
    apply Interleaves.peer w.1 w.2 (code w (by simp)) (data w (by simp))
    apply ih
    · intro z member; exact code z (by simp [member])
    · intro z member; exact data z (by simp [member])
    · exact run

/-- Every finite selection of peer writes at instruction boundaries is
realized by actual fetched CPU steps with the same observations. -/
theorem retires_schedule {layout : Layout} {base : BitVec 64} {s t : State} {events : List Access}
    (run : Retires layout (program layout base) events s t)
    (slots : List (List (BitVec 64 × BitVec 8))) (size : slots.length = events.length + 1)
    (code : ∀ w ∈ slots.flatten, ∀ event ∈ events, ∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ w.1)
    (data : ∀ w ∈ slots.flatten, ∀ event ∈ events, ∀ p n, event.2 = some (p, n) → ∀ i : Fin n, p + BitVec.ofNat 64 i.val ≠ w.1) :
    Interleaves layout (program layout base) events s (applyStateWrites t slots.flatten) := by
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
        apply peers_before first
        · intro w member event impossible; cases impossible
        · intro w member event impossible; cases impossible
        · exact .done _
  | cons event rest ih =>
    cases run with
    | next one tail =>
      cases slots with
      | nil => simp at size
      | cons first later =>
        have laterSize : later.length = rest.length + 1 := by simpa using size
        have firstCode : ∀ w ∈ first, ∀ e ∈ event :: rest, ∀ j : Fin 4, e.1 + BitVec.ofNat 64 j.val ≠ w.1 := by
          intro w member; apply code w; simp [member]
        have firstData : ∀ w ∈ first, ∀ e ∈ event :: rest, ∀ p n, e.2 = some (p, n) → ∀ i : Fin n, p + BitVec.ofNat 64 i.val ≠ w.1 := by
          intro w member; apply data w; simp [member]
        have laterCode : ∀ w ∈ later.flatten, ∀ e ∈ rest, ∀ j : Fin 4, e.1 + BitVec.ofNat 64 j.val ≠ w.1 := by
          intro w member e eMember; apply code w <;> simp [member, eMember]
        have laterData : ∀ w ∈ later.flatten, ∀ e ∈ rest, ∀ p n, e.2 = some (p, n) → ∀ i : Fin n, p + BitVec.ofNat 64 i.val ≠ w.1 := by
          intro w member e eMember; apply data w <;> simp [member, eMember]
        have replay := retires_patches (Retires.next one tail) first firstCode firstData
        cases replay with
        | next firstStep restSteps =>
          have scheduled := ih restSteps later laterSize laterCode laterData
          have all := Interleaves.cpu firstStep scheduled
          have combined := peers_before first firstCode firstData all
          simpa [List.flatten_cons, applyStateWrites_append] using combined

end Libp2p.ShellPollSet.ARM64
