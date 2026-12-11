import Proofs.GsReadyARM64
import Proofs.VarintLengthARM64Concurrency
import Proofs.ShellSockaddrARM64Memory

namespace Libp2p.GsReady.ARM64

open Arm64
open ShellSockaddr.ARM64 (Frame)
open Libp2p.VarintLength.ARM64 (patchState applyStateWrites applyStateWrites_append
  canRead_patch read64_patch write8_allPerm write64_commute_patch)

private theorem patchFrame (m : Memory) (a : BitVec 64) (b : BitVec 8) :
    Frame m (m.write8 a b) (fun p => p = a) := by
  have inside : Libp2p.ShellRoom.InBytes a a 1 := ⟨0, by simp⟩
  have frame : ShellSockaddr.ARM64.Frame m (m.write8 a b) (fun z => Libp2p.ShellRoom.InBytes z a 1) :=
    ShellSockaddr.ARM64.Frame.write8 inside
  refine ⟨frame.1, fun z apart => frame.2 z ?_⟩
  rintro ⟨i, hit⟩
  have index : i = 0 := by apply Fin.ext; have := i.isLt; omega
  exact apart (by simpa [index] using hit)

private theorem load32_patch (p : Program) (s : State) (a : BitVec 64) (b : BitVec 8)
    (base dst : Reg) (off : BitVec 64) (ordinary : base ≠ .sp) (grant : s.mem.canRead (s.readReg64 base + off) 4 = true)
    (apart : ∀ i : Fin 4, s.readReg64 base + off + BitVec.ofNat 64 i.val ≠ a) :
    p.evalInst (.ldr .W32 .W32 false dst (.Offset base off)) (patchState s a b) =
      patchState (p.evalInst (.ldr .W32 .W32 false dst (.Offset base off)) s) a b := by
  have frame := patchFrame s.mem a b
  have pg : (patchState s a b).mem.canRead ((patchState s a b).readReg64 base + off) 4 = true :=
    (frame.canRead _ _ apart).trans grant
  rw [ShellAddress.ARM64.read32 p _ base dst off ordinary pg, ShellAddress.ARM64.read32 p s base dst off ordinary grant]
  change ((s.setMem (s.mem.write8 a b)).writeReg64 dst (((s.mem.write8 a b).read32 _).setWidth 64)).advancePC = _
  rw [show (patchState s a b).readReg64 base = s.readReg64 base from rfl]
  rw [frame.read32 _ apart]
  rfl

private theorem load_patch (base : BitVec 64) (s : State) (a : BitVec 64) (b : BitVec 8)
    (dst : Reg) (off : BitVec 64)
    (grant : accessGranted s (.ldr .W64 .X64 false dst (.Offset .x0 off)))
    (apart : ∀ i : Fin 8, s.readReg64 .x0 + off + BitVec.ofNat 64 i.val ≠ a) :
    let inst := Instr.ldr .W64 .X64 false dst (.Offset .x0 off)
    (program base).evalInst inst (patchState s a b) =
      patchState ((program base).evalInst inst s) a b ∧
    accessGranted (patchState s a b) inst ∧ observe (patchState s a b) inst = observe s inst := by
  let p := s.readReg64 .x0 + off
  have pg : (s.mem.write8 a b).canRead p 8 = true := (canRead_patch s.mem p a b apart).trans grant
  refine ⟨?_, pg, rfl⟩
  change (ShellSize.ARM64.program base).evalInst _ _ =
    patchState ((ShellSize.ARM64.program base).evalInst _ _) a b
  rw [ShellSize.ARM64.load base s dst off grant, ShellSize.ARM64.load base _ dst off pg]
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
  rcases leaf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have disjoint := apart _ 4 rfl
    exact ⟨load32_patch _ s a b .x0 x2 4 (by decide) grant disjoint,
      ((patchFrame s.mem a b).canRead _ _ disjoint).trans grant, rfl⟩
  · exact ⟨rfl, trivial, rfl⟩
  · refine ⟨?_, trivial, rfl⟩
    rw [ShellAddress.ARM64.branchNe, ShellAddress.ARM64.branchNe]
    cases z : s.pstate.z <;> simp only [show (patchState s a b).pstate.z = s.pstate.z from rfl, z] <;> rfl
  · exact load_patch base s a b x2 72 grant (apart _ 8 rfl)
  · exact ⟨rfl, trivial, rfl⟩
  · refine ⟨?_, trivial, rfl⟩
    rw [ShellAddress.ARM64.branchEq, ShellAddress.ARM64.branchEq]
    cases z : s.pstate.z <;> simp only [show (patchState s a b).pstate.z = s.pstate.z from rfl, z] <;> rfl
  · exact load_patch base s a b x2 80 grant (apart _ 8 rfl)
  · exact ⟨rfl, trivial, rfl⟩
  · exact ⟨rfl, trivial, rfl⟩
  · exact ⟨rfl, trivial, rfl⟩
  · exact ⟨rfl, trivial, rfl⟩
  · have g : s.mem.canWrite (s.readReg64 .x1) 8 = true := by simpa [accessGranted, evalAddrMode] using grant
    have d : ∀ i : Fin 8, s.readReg64 .x1 + BitVec.ofNat 64 i.val ≠ a := by
      simpa using apart (s.readReg64 .x1 + 0) 8 rfl
    have pg : (patchState s a b).mem.canWrite ((patchState s a b).readReg64 .x1) 8 = true := by
      change (s.mem.write8 a b).canWrite (s.readReg64 .x1) 8 = true
      simpa only [Memory.canWrite, write8_allPerm] using g
    refine ⟨?_, by simpa [accessGranted, evalAddrMode] using pg, rfl⟩
    change (ShellSize.ARM64.program base).evalInst (.str .X64 x2 (.Offset .x1 0#64)) (patchState s a b) =
      patchState ((ShellSize.ARM64.program base).evalInst (.str .X64 x2 (.Offset .x1 0#64)) s) a b
    rw [ShellSize.ARM64.store base _ x2 .x1 (by decide) pg,
      ShellSize.ARM64.store base s x2 .x1 (by decide) g]
    have swap := write64_commute_patch s.mem (s.readReg64 .x1) a (s.readReg64 x2) b
      (fun i eq => d i eq.symm)
    change (s.setMem ((s.mem.write8 a b).write64 (s.readReg64 .x1) (s.readReg64 x2))).advancePC = _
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

end Libp2p.GsReady.ARM64
