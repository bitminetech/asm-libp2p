import Requirements.EventRoomARM64
import Proofs.VarintLengthARM64Concurrency
import Proofs.ShellSizeARM64Steps

namespace Libp2p.EventRoom.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (patchState applyStateWrites applyStateWrites_append
  canRead_patch read64_patch write8_allPerm write64_commute_patch)

private theorem load_effect (base : Addr) (s : State) (dst src : Reg) (off : Addr)
    (notStack : src ≠ .sp) (grant : s.mem.canRead (s.readReg64 src + off) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false dst (.Offset src off)) s =
      (s.writeReg64 dst (s.mem.read64 (s.readReg64 src + off))).advancePC := by
  have checking : checkAddrSPAligned s (.Offset src off) = true := by
    cases src <;> simp_all [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg]
  simp [Program.evalInst, execInstWithSvc, execLdr, evalAddrMode, checking, grant,
    Memory.readSized, State.writeReg]

private theorem load_patch (base : Addr) (s : State) (a : Addr) (b : BitVec 8)
    (dst src : Reg) (off : Addr) (notStack : src ≠ .sp)
    (grant : accessGranted s (.ldr .W64 .X64 false dst (.Offset src off)))
    (apart : ∀ i : Fin 8, s.readReg64 src + off + BitVec.ofNat 64 i.val ≠ a) :
    let inst := Instr.ldr .W64 .X64 false dst (.Offset src off)
    (program base).evalInst inst (patchState s a b) =
      patchState ((program base).evalInst inst s) a b ∧
    accessGranted (patchState s a b) inst ∧ observe (patchState s a b) inst = observe s inst := by
  let p := s.readReg64 src + off
  have pg : (s.mem.write8 a b).canRead p 8 = true := (canRead_patch s.mem p a b apart).trans grant
  refine ⟨?_, pg, rfl⟩
  dsimp only
  rw [load_effect base s dst src off notStack grant, load_effect base _ dst src off notStack pg]
  change ((s.setMem (s.mem.write8 a b)).writeReg64 dst ((s.mem.write8 a b).read64 p)).advancePC = _
  rw [read64_patch s.mem p a b apart]
  rfl

private theorem instruction_patch (base : BitVec 64) (s : State)
    (a : BitVec 64) (b : BitVec 8) (inst : Instr)
    (leaf : inst ∈ instructions) (grant : accessGranted s inst)
    (apart : ∀ p n, (observe s inst).2 = some (p, n) → ∀ i : Fin n, p + BitVec.ofNat 64 i.val ≠ a) :
    (program base).evalInst inst (patchState s a b) =
      patchState ((program base).evalInst inst s) a b ∧
    accessGranted (patchState s a b) inst ∧ observe (patchState s a b) inst = observe s inst := by
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at leaf
  rcases leaf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact load_patch base s a b (.gpr 3#5) .x1 8#64 (by decide) grant (apart _ 8 rfl)
  · exact ⟨rfl, trivial, rfl⟩
  · refine ⟨?_, trivial, rfl⟩
    change (if !s.pstate.z then (patchState s a b).setPC (s.pc + 44)
      else (patchState s a b).advancePC) =
        patchState (if !s.pstate.z then s.setPC (s.pc + 44) else s.advancePC) a b
    split <;> rfl
  · exact load_patch base s a b (.gpr 4#5) .x1 0#64 (by decide) grant (apart _ 8 rfl)
  · exact load_patch base s a b (.gpr 5#5) .x0 1504#64 (by decide) grant (apart _ 8 rfl)
  · exact ⟨rfl, trivial, rfl⟩
  · exact load_patch base s a b (.gpr 6#5) (.gpr 5#5) 0#64 (by decide) grant (apart _ 8 rfl)
  · exact ⟨rfl, trivial, rfl⟩
  · exact load_patch base s a b (.gpr 7#5) (.gpr 5#5) 16#64 (by decide) grant (apart _ 8 rfl)
  · exact ⟨rfl, trivial, rfl⟩
  · exact ⟨rfl, trivial, rfl⟩
  · refine ⟨?_, trivial, rfl⟩
    simp [Program.evalInst, execInstWithSvc, execCondSelect, ConditionHolds, patchState,
      State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.setMem, State.advancePC]
  · exact ⟨rfl, trivial, rfl⟩
  · exact ⟨rfl, trivial, rfl⟩
  · refine ⟨?_, trivial, rfl⟩
    change (if !s.pstate.z then (patchState s a b).setPC (s.pc + 20)
      else (patchState s a b).advancePC) =
        patchState (if !s.pstate.z then s.setPC (s.pc + 20) else s.advancePC) a b
    split <;> rfl
  · exact load_patch base s a b (.gpr 6#5) .x1 24#64 (by decide) grant (apart _ 8 rfl)
  · exact ⟨rfl, trivial, rfl⟩
  · exact ⟨rfl, trivial, rfl⟩
  · exact ⟨rfl, trivial, rfl⟩
  · exact ⟨rfl, trivial, rfl⟩
  · refine ⟨?_, trivial, rfl⟩
    change (if !s.pstate.z then (patchState s a b).setPC (s.pc + 20)
      else (patchState s a b).advancePC) =
        patchState (if !s.pstate.z then s.setPC (s.pc + 20) else s.advancePC) a b
    split <;> rfl
  · exact load_patch base s a b (.gpr 6#5) .x0 1336#64 (by decide) grant (apart _ 8 rfl)
  · exact ⟨rfl, trivial, rfl⟩
  · exact ⟨rfl, trivial, rfl⟩
  · exact ⟨rfl, trivial, rfl⟩
  · exact ⟨rfl, trivial, rfl⟩
  · refine ⟨?_, trivial, rfl⟩
    change (if s.pstate.z then (patchState s a b).setPC (s.pc + 28)
      else (patchState s a b).advancePC) =
        patchState (if s.pstate.z then s.setPC (s.pc + 28) else s.advancePC) a b
    split <;> rfl
  · exact ⟨rfl, trivial, rfl⟩
  · refine ⟨?_, trivial, rfl⟩
    change (if s.pstate.z then (patchState s a b).setPC (s.pc + 20)
      else (patchState s a b).advancePC) =
        patchState (if s.pstate.z then s.setPC (s.pc + 20) else s.advancePC) a b
    split <;> rfl
  · exact ⟨rfl, trivial, rfl⟩
  · refine ⟨?_, trivial, rfl⟩
    change (if s.pstate.z then (patchState s a b).setPC (s.pc + 12)
      else (patchState s a b).advancePC) =
        patchState (if s.pstate.z then s.setPC (s.pc + 12) else s.advancePC) a b
    split <;> rfl
  · exact ⟨rfl, trivial, rfl⟩
  · exact ⟨rfl, trivial, rfl⟩
  · exact ⟨rfl, trivial, rfl⟩
  · have g : s.mem.canWrite (s.readReg64 x2) 8 = true := by simpa [accessGranted, evalAddrMode] using grant
    have d : ∀ i : Fin 8, s.readReg64 x2 + BitVec.ofNat 64 i.val ≠ a := by
      simpa using apart (s.readReg64 x2 + 0) 8 rfl
    have pg : (patchState s a b).mem.canWrite ((patchState s a b).readReg64 x2) 8 = true := by
      change (s.mem.write8 a b).canWrite (s.readReg64 x2) 8 = true
      simpa only [Memory.canWrite, write8_allPerm] using g
    refine ⟨?_, by simpa [accessGranted, evalAddrMode] using pg, rfl⟩
    change (ShellSize.ARM64.program base).evalInst (.str .X64 (.gpr 6#5) (.Offset x2 0#64)) (patchState s a b) =
      patchState ((ShellSize.ARM64.program base).evalInst (.str .X64 (.gpr 6#5) (.Offset x2 0#64)) s) a b
    rw [ShellSize.ARM64.store base _ (.gpr 6#5) x2 (by decide) pg,
      ShellSize.ARM64.store base s (.gpr 6#5) x2 (by decide) g]
    have swap := write64_commute_patch s.mem (s.readReg64 x2) a (s.readReg64 (.gpr 6#5)) b
      (fun i eq => d i eq.symm)
    change (s.setMem ((s.mem.write8 a b).write64 (s.readReg64 x2) (s.readReg64 (.gpr 6#5)))).advancePC = _
    rw [swap]
    rfl
  · exact ⟨rfl, trivial, rfl⟩
  · exact ⟨rfl, trivial, rfl⟩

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

private theorem patched_exec (base : BitVec 64) (s : State)
    (a : BitVec 64) (b : BitVec 8) (i : Instr)
    (running : s.status = .Running) (fetched : (program base).fetchMem s.mem s.pc = some i)
    (leaf : i ∈ instructions) (grant : accessGranted s i)
    (code : ∀ j : Fin 4, s.pc + BitVec.ofNat 64 j.val ≠ a)
    (data : ∀ p n, (observe s i).2 = some (p, n) → ∀ j : Fin n, p + BitVec.ofNat 64 j.val ≠ a) :
    ObservedStep (program base) (patchState s a b)
      (patchState ((program base).evalInst i s) a b) (observe s i) := by
  obtain ⟨commute, allowed, eventSame⟩ := instruction_patch base s a b i leaf grant data
  rw [← commute, ← eventSame]
  have live : (patchState s a b).status = .Running := running
  exact @ObservedStep.exec (program base) (patchState s a b) i
    live ((fetch_patch (program base) s a b code).trans fetched) leaf allowed

theorem observed_patch {base : BitVec 64} {s t : State} {event : Access}
    (step : ObservedStep (program base) s t event) (a : BitVec 64) (b : BitVec 8)
    (code : ∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ a)
    (data : ∀ p n, event.2 = some (p, n) → ∀ i : Fin n, p + BitVec.ofNat 64 i.val ≠ a) :
    ObservedStep (program base) (patchState s a b) (patchState t a b) event := by
  cases step with
  | @exec inst running fetched leaf grant =>
    exact patched_exec base s a b inst running fetched leaf grant code data

end

theorem retires_patch {base : BitVec 64} {s t : State} {trace : List Access}
    (run : Retires (program base) trace s t) (a : BitVec 64) (b : BitVec 8)
    (code : ∀ event ∈ trace, ∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ a)
    (data : ∀ event ∈ trace, ∀ p n, event.2 = some (p, n) → ∀ i : Fin n, p + BitVec.ofNat 64 i.val ≠ a) :
    Retires (program base) trace (patchState s a b) (patchState t a b) := by
  induction run with
  | done => exact .done _
  | next one rest ih =>
    exact .next (observed_patch one a b (code _ (by simp)) (data _ (by simp)))
      (ih (fun event member => code event (by simp [member]))
        (fun event member => data event (by simp [member])))

theorem retires_patches {base : BitVec 64} {s t : State} {events : List Access}
    (run : Retires (program base) events s t) (writes : List (BitVec 64 × BitVec 8))
    (code : ∀ w ∈ writes, ∀ event ∈ events, ∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ w.1)
    (data : ∀ w ∈ writes, ∀ event ∈ events, ∀ p n, event.2 = some (p, n) → ∀ i : Fin n, p + BitVec.ofNat 64 i.val ≠ w.1) :
    Retires (program base) events (applyStateWrites s writes) (applyStateWrites t writes) := by
  induction writes generalizing s t with
  | nil => exact run
  | cons w tail ih =>
    change Retires (program base) events (applyStateWrites (patchState s w.1 w.2) tail)
      (applyStateWrites (patchState t w.1 w.2) tail)
    apply ih (retires_patch run w.1 w.2 (code w (by simp)) (data w (by simp)))
    · intro z member; exact code z (by simp [member])
    · intro z member; exact data z (by simp [member])

theorem peers_before {base : BitVec 64} {s t : State} {events : List Access}
    (writes : List (BitVec 64 × BitVec 8))
    (code : ∀ w ∈ writes, ∀ event ∈ events, ∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ w.1)
    (data : ∀ w ∈ writes, ∀ event ∈ events, ∀ p n, event.2 = some (p, n) → ∀ i : Fin n, p + BitVec.ofNat 64 i.val ≠ w.1)
    (run : Interleaves (program base) events (applyStateWrites s writes) t) :
    Interleaves (program base) events s t := by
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
theorem retires_schedule {base : BitVec 64} {s t : State} {events : List Access}
    (run : Retires (program base) events s t)
    (slots : List (List (BitVec 64 × BitVec 8))) (size : slots.length = events.length + 1)
    (code : ∀ w ∈ slots.flatten, ∀ event ∈ events, ∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ w.1)
    (data : ∀ w ∈ slots.flatten, ∀ event ∈ events, ∀ p n, event.2 = some (p, n) → ∀ i : Fin n, p + BitVec.ofNat 64 i.val ≠ w.1) :
    Interleaves (program base) events s (applyStateWrites t slots.flatten) := by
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

end Libp2p.EventRoom.ARM64
