import Proofs.VarintGetARM64
import Proofs.VarintPutARM64Concurrency

namespace Libp2p.VarintGet.ARM64

open Arm64
open Libp2p.VarintPut.ARM64
  (patchState write64_commute_patch read64_patch canRead_patch write8_allPerm)

def Avoids (address : Word) (event : Event) : Prop :=
  (∀ offset : Fin 4, event.1 + BitVec.ofNat 64 offset.val ≠ address) ∧
  (∀ access ∈ event.2, ∀ index < access.size,
    access.address + BitVec.ofNat 64 index ≠ address)

theorem load_extent_patch (base : Word) (s : State) (address : Word) (value : BitVec 8)
    (offset : Word) (target : Reg)
    (grant : s.mem.canRead (s.readReg64 .x1 + offset) 8 = true)
    (apart : ∀ i : Fin 8, s.readReg64 .x1 + offset + BitVec.ofNat 64 i.val ≠ address) :
    (program base).evalInst (.ldr .W64 .X64 false target (.Offset .x1 offset)) (patchState s address value) =
      patchState ((program base).evalInst (.ldr .W64 .X64 false target (.Offset .x1 offset)) s)
        address value := by
  have patched : (patchState s address value).mem.canRead
      ((patchState s address value).readReg64 .x1 + offset) 8 = true := by
    change (s.mem.write8 address value).canRead (s.readReg64 .x1 + offset) 8 = true
    rw [canRead_patch _ _ _ _ apart]
    exact grant
  rw [load_extent _ _ _ _ patched, load_extent _ _ _ _ grant]
  change ((s.setMem (s.mem.write8 address value)).writeReg64 target
    ((s.mem.write8 address value).read64 (s.readReg64 .x1 + offset))).advancePC = _
  rw [read64_patch _ _ _ _ apart]
  rfl

theorem load_group_patch (base : Word) (s : State) (address : Word) (value : BitVec 8)
    (grant : s.mem.canRead (s.readReg64 .x0 + s.readReg64 .x3) 1 = true)
    (apart : s.readReg64 .x0 + s.readReg64 .x3 ≠ address) :
    (program base).evalInst (.ldr .W32 .B8 false (.gpr 6) (.RegOffset .x0 .x3 .UXTX 0))
        (patchState s address value) =
      patchState ((program base).evalInst
        (.ldr .W32 .B8 false (.gpr 6) (.RegOffset .x0 .x3 .UXTX 0)) s) address value := by
  have readable : (patchState s address value).mem.canRead
      ((patchState s address value).readReg64 .x0 + (patchState s address value).readReg64 .x3) 1 = true := by
    change (s.mem.write8 address value).canRead (s.readReg64 .x0 + s.readReg64 .x3) 1 = true
    simpa [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree, Memory.perm,
      Memory.rawPerm, Memory.isLazyFree, Memory.write8, apart] using grant
  rw [load_group _ _ readable, load_group _ _ grant]
  change ((s.setMem (s.mem.write8 address value)).writeReg64 (.gpr 6)
    (((s.mem.write8 address value).read8 (s.readReg64 .x0 + s.readReg64 .x3)).zeroExtend 64)).advancePC = _
  simp [Memory.read8, Memory.write8, apart]
  rfl

theorem store_result_patch (base : Word) (s : State) (address : Word) (value : BitVec 8)
    (first : s.mem.canWrite (s.readReg64 .x2) 8 = true)
    (second : s.mem.canWrite (s.readReg64 .x2 + 8) 8 = true)
    (apart : ∀ i : Fin 16, address ≠ s.readReg64 .x2 + BitVec.ofNat 64 i.val) :
    (program base).evalInst (.stp .W64 (.gpr 5) .x3 (.Offset .x2 0)) (patchState s address value) =
      patchState ((program base).evalInst (.stp .W64 (.gpr 5) .x3 (.Offset .x2 0)) s) address value := by
  have patched (offset : Word) (grant : s.mem.canWrite (s.readReg64 .x2 + offset) 8 = true) :
      (patchState s address value).mem.canWrite ((patchState s address value).readReg64 .x2 + offset) 8 = true := by
    change (s.mem.write8 address value).canWrite (s.readReg64 .x2 + offset) 8 = true
    simpa only [Memory.canWrite, write8_allPerm] using grant
  have firstPatch := patched 0#64 (by simpa using first)
  simp only [BitVec.add_zero] at firstPatch
  have secondPatch := patched 8 second
  rw [store_result _ _ firstPatch secondPatch, store_result _ _ first second]
  have left (i : Fin 8) : address ≠ s.readReg64 .x2 + BitVec.ofNat 64 i.val :=
    apart ⟨i.val, by omega⟩
  have right (i : Fin 8) : address ≠ (s.readReg64 .x2 + 8) + BitVec.ofNat 64 i.val := by
    have convert : (s.readReg64 .x2 + 8) + BitVec.ofNat 64 i.val =
        s.readReg64 .x2 + BitVec.ofNat 64 (8 + i.val) := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      rfl
    rw [convert]
    exact apart ⟨8 + i.val, by omega⟩
  change (s.setMem (((s.mem.write8 address value).write64 (s.readReg64 .x2)
    (s.readReg64 (.gpr 5))).write64 (s.readReg64 .x2 + 8) (s.readReg64 .x3))).advancePC = _
  rw [write64_commute_patch _ _ _ _ _ left, write64_commute_patch _ _ _ _ _ right]
  rfl

theorem accesses_patch (s : State) (address : Word) (value : BitVec 8)
    (inst : Instr) (leaf : inst ∈ instructions) :
    dataAccesses (patchState s address value) inst = dataAccesses s inst := by
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at leaf
  rcases leaf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

set_option maxRecDepth 4096 in
theorem eval_patch (base : Word) (s : State) (address : Word) (value : BitVec 8)
    (inst : Instr) (leaf : inst ∈ instructions)
    (grant : ∀ access ∈ dataAccesses s inst, accessGranted s access)
    (apart : ∀ access ∈ dataAccesses s inst, ∀ index < access.size,
      access.address + BitVec.ofNat 64 index ≠ address) :
    (program base).evalInst inst (patchState s address value) =
      patchState ((program base).evalInst inst s) address value := by
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at leaf
  rcases leaf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try rfl
  all_goals try
    simp only [Program.evalInst, execInstWithSvc, patchState, State.setMem]
    split <;> simp_all [State.setPC, State.advancePC, State.readReg, State.readReg64]
    done
  · apply load_extent_patch
    · exact grant ⟨s.readReg64 .x1 + 8, 8, false⟩ (by simp [dataAccesses, evalAddrMode])
    · intro index
      exact apart ⟨s.readReg64 .x1 + 8, 8, false⟩ (by simp [dataAccesses, evalAddrMode]) index.val index.isLt
  · apply load_extent_patch
    · exact grant ⟨s.readReg64 .x1 + 0, 8, false⟩ (by simp [dataAccesses, evalAddrMode])
    · intro index
      exact apart ⟨s.readReg64 .x1 + 0, 8, false⟩ (by simp [dataAccesses, evalAddrMode]) index.val index.isLt
  · have member : (⟨s.readReg64 .x0 + s.readReg64 .x3, 1, false⟩ : Access) ∈
        dataAccesses s (.ldr .W32 .B8 false (.gpr 6) (.RegOffset .x0 .x3 .UXTX 0)) := by
      simp [dataAccesses, evalAddrMode, extendVal]
    apply load_group_patch _ _ _ _ (grant _ member)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      apart _ member 0 (by change 0 < 1; decide)
  · change (if (s.readReg .W32 (.gpr 6) == 0#64) = true then
        (patchState s address value).setPC (s.pc + 44)
      else (patchState s address value).advancePC) =
      patchState (if (s.readReg .W32 (.gpr 6) == 0#64) = true then s.setPC (s.pc + 44)
        else s.advancePC) address value
    split <;> rfl
  · have member : (⟨s.readReg64 .x2, 16, true⟩ : Access) ∈
        dataAccesses s (.stp .W64 (.gpr 5) .x3 (.Offset .x2 0)) := by
      simp [dataAccesses, evalAddrMode]
    have writes := grant _ member
    change s.mem.canWrite (s.readReg64 .x2) 8 = true ∧
      s.mem.canWrite (s.readReg64 .x2 + 8) 8 = true at writes
    exact store_result_patch _ _ _ _ writes.1 writes.2 (fun index => (apart _ member index.val index.isLt).symm)

theorem fetch_patch (base : BitVec 64) (s : State) (a : BitVec 64) (b : BitVec 8)
    (stable : ∀ j : Fin 4, s.pc + BitVec.ofNat 64 j.val ≠ a) :
    (program base).fetchMem (patchState s a b).mem (patchState s a b).pc =
      (program base).fetchMem s.mem s.pc := by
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
  change (program base).fetchMem (s.mem.write8 a b) s.pc = _
  simp only [Program.fetchMem, Memory.canExec, write8_allPerm, Memory.read32, Memory.read8,
    h0, h1, h2, h3]

theorem canRead_disjoint (memory : Memory) (pointer address : Word) (value : BitVec 8)
    (size : Nat) (apart : ∀ index < size, pointer + BitVec.ofNat 64 index ≠ address) :
    (memory.write8 address value).canRead pointer size = memory.canRead pointer size := by
  have same : (memory.write8 address value).allNoLazyFree pointer size =
      memory.allNoLazyFree pointer size := by
    induction size generalizing pointer with
    | zero => rfl
    | succ size ih =>
      have head : pointer ≠ address := by
        simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
          apart 0 (by omega)
      have later (index : Nat) (hi : index < size) :
          pointer + 1#64 + BitVec.ofNat 64 index ≠ address := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact apart (1 + index) (by omega)
      have sameHead : (memory.write8 address value).isLazyFree pointer =
          memory.isLazyFree pointer := by
        simp only [Memory.isLazyFree, Memory.write8, head, ite_false]
      simp only [Memory.allNoLazyFree, sameHead, ih _ later]
  simp only [Memory.canRead, write8_allPerm, same]

theorem grant_patch (s : State) (address : Word) (value : BitVec 8) (access : Access)
    (granted : accessGranted s access)
    (apart : ∀ index < access.size, access.address + BitVec.ofNat 64 index ≠ address) :
    accessGranted (patchState s address value) access := by
  by_cases write : access.write = true
  · simp only [accessGranted, write, if_true] at granted ⊢
    simpa only [patchState, State.setMem, Memory.canWrite, write8_allPerm] using granted
  · simp only [accessGranted, write] at granted ⊢
    simpa only [patchState, State.setMem, canRead_disjoint _ _ _ _ _ apart] using granted

theorem observed_patch {base : Word} {s t : State} {event : Event}
    (one : ObservedStep (program base) s t event) (address : Word) (value : BitVec 8)
    (apart : Avoids address event) :
    ObservedStep (program base) (patchState s address value) (patchState t address value) event := by
  cases one with
  | exec running fetched leaf grants =>
    rcases apart with ⟨code, data⟩
    have fetchedPatch := (fetch_patch base s address value code).trans fetched
    have commute := eval_patch base s address value _ leaf grants data
    have accesses := accesses_patch s address value _ leaf
    rw [← commute]
    have updated := ObservedStep.exec (p := program base) (state := patchState s address value)
      running fetchedPatch leaf (fun access member =>
        grant_patch s address value access (grants access (by simpa only [accesses] using member))
          (data access (by simpa only [accesses] using member)))
    simpa only [accesses] using updated

theorem Run.patch {base : Word} {s t : State} {events : List Event}
    (run : Run (program base) s events t) (address : Word) (value : BitVec 8)
    (apart : ∀ event ∈ events, Avoids address event) :
    Run (program base) (patchState s address value) events (patchState t address value) := by
  induction run with
  | done => exact .done _
  | next one rest ih =>
    exact .next (observed_patch one address value (apart _ (by simp)))
      (ih (fun event member => apart event (by simp [member])))

abbrev PeerWrite := Word × BitVec 8

def patches (s : State) (writes : List PeerWrite) : State :=
  writes.foldl (fun state write => patchState state write.1 write.2) s

theorem patches_pc (s : State) (writes : List PeerWrite) : (patches s writes).pc = s.pc := by
  induction writes generalizing s with
  | nil => rfl
  | cons write rest ih => exact ih (patchState s write.1 write.2)

theorem Run.patchAll {base : Word} {s t : State} {events : List Event}
    (run : Run (program base) s events t) (writes : List PeerWrite)
    (apart : ∀ write ∈ writes, ∀ event ∈ events, Avoids write.1 event) :
    Run (program base) (patches s writes) events (patches t writes) := by
  induction writes generalizing s t with
  | nil => exact run
  | cons write rest ih =>
    exact ih (run.patch write.1 write.2 (apart write (by simp)))
      (fun w member => apart w (by simp [member]))

/-- CPU and peer progress stop at the first visit to the caller's return address. -/
inductive ScheduledReturn (p : Program) (stop : Word) : State → List Event → State → Prop
  | done (s : State) (returned : s.pc = stop) : ScheduledReturn p stop s [] s
  | cpu {s t u : State} {event : Event} {trace : List Event} (before : s.pc ≠ stop)
      (one : ObservedStep p s t event) (rest : ScheduledReturn p stop t trace u) :
      ScheduledReturn p stop s (event :: trace) u
  | peer {s t : State} {trace : List Event} (before : s.pc ≠ stop) (write : PeerWrite)
      (apart : ∀ event ∈ trace, Avoids write.1 event)
      (rest : ScheduledReturn p stop (patchState s write.1 write.2) trace t) :
      ScheduledReturn p stop s trace t

private theorem peers_before {p : Program} {stop : Word} {s t : State} {events : List Event}
    (writes : List PeerWrite) (before : s.pc ≠ stop)
    (apart : ∀ write ∈ writes, ∀ event ∈ events, Avoids write.1 event)
    (run : ScheduledReturn p stop (patches s writes) events t) :
    ScheduledReturn p stop s events t := by
  induction writes generalizing s with
  | nil => exact run
  | cons write rest ih =>
    exact .peer before write (apart write (by simp))
      (ih (s := patchState s write.1 write.2) before (fun w member => apart w (by simp [member])) run)

theorem Run.schedule {base stop : Word} {s t : State} {events : List Event}
    (run : Run (program base) s events t) (returned : t.pc = stop)
    (first : ∀ event ∈ events, event.1 ≠ stop)
    (slots : List (List PeerWrite)) (size : slots.length = events.length)
    (apart : ∀ write ∈ slots.flatten, ∀ event ∈ events, Avoids write.1 event) :
    ScheduledReturn (program base) stop s events (patches t slots.flatten) := by
  induction events generalizing s t slots with
  | nil =>
    cases run
    have empty : slots = [] := List.length_eq_zero_iff.mp size
    subst slots
    exact .done _ returned
  | cons event tail ih =>
    cases run with
    | next one rest =>
      cases slots with
      | nil => simp at size
      | cons now later =>
        have nowApart : ∀ w ∈ now, ∀ e ∈ event :: tail, Avoids w.1 e := by
          intro w member
          exact apart w (by simp [member])
        have laterApart : ∀ w ∈ later.flatten, ∀ e ∈ tail, Avoids w.1 e := by
          intro w m e k
          exact apart w (by simp [m]) e (by simp [k])
        have replay := (Run.next one rest).patchAll now nowApart
        cases replay with
        | next start after =>
          have firstPc : s.pc = event.1 := by cases one; rfl
          have before : s.pc ≠ stop := firstPc ▸ first event (by simp)
          have beforePatch : (patches s now).pc ≠ stop := by rw [patches_pc]; exact before
          have laterSize : later.length = tail.length := by simpa using size
          have ended : (patches t now).pc = stop := (patches_pc t now).trans returned
          have suffix := ih after ended (fun e h => first e (by simp [h])) later laterSize laterApart
          have combined := peers_before now before nowApart (ScheduledReturn.cpu beforePatch start suffix)
          simpa [patches, List.flatten_cons, List.foldl_append] using combined

end Libp2p.VarintGet.ARM64
