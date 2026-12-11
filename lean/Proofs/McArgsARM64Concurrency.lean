import Proofs.McArgsARM64
import Proofs.VarintLengthARM64Concurrency

namespace Libp2p.McArgs.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (canRead_patch read64_patch write8_allPerm write64_commute_patch)

private theorem load64_patch (base : Address) (s : State) (a : Address) (b : BitVec 8)
    (dst : Reg) (src : BitVec 5) (off : Address)
    (grant : granted s (.ldr .W64 .X64 false dst (.Offset (.gpr src) off)))
    (apart : ∀ i : Fin 8, s.readReg64 (.gpr src) + off + BitVec.ofNat 64 i.val ≠ a) :
    let inst := Instr.ldr .W64 .X64 false dst (.Offset (.gpr src) off)
    (program base).evalInst inst (patchState s a b) =
      patchState ((program base).evalInst inst s) a b ∧ granted (patchState s a b) inst := by
  let p := s.readReg64 (.gpr src) + off
  have pg : (s.mem.write8 a b).canRead p 8 = true := (canRead_patch s.mem p a b apart).trans grant
  refine ⟨?_, pg⟩
  have eval (t : State) (valid : t.mem.canRead (t.readReg64 (.gpr src) + off) 8 = true) :
      (program base).evalInst (.ldr .W64 .X64 false dst (.Offset (.gpr src) off)) t =
        (t.writeReg64 dst (t.mem.read64 (t.readReg64 (.gpr src) + off))).advancePC := by
    change (if !t.mem.canRead (t.readReg64 (.gpr src) + off) 8 then _ else _) = _
    simp [valid, Memory.readSized, State.writeReg]
  rw [eval s grant, eval (patchState s a b) pg]
  change ((s.setMem (s.mem.write8 a b)).writeReg64 dst ((s.mem.write8 a b).read64 p)).advancePC = _
  rw [read64_patch s.mem p a b apart]
  rfl

private theorem store_patch (base : Address) (s : State) (a : Address) (b : BitVec 8)
    (dst : BitVec 5)
    (grant : granted s (.str .X64 x5 (.Offset (.gpr dst) 0)))
    (apart : ∀ i : Fin 8, s.readReg64 (.gpr dst) + 0#64 + BitVec.ofNat 64 i.val ≠ a) :
    let inst := Instr.str .X64 x5 (.Offset (.gpr dst) 0)
    (program base).evalInst inst (patchState s a b) =
      patchState ((program base).evalInst inst s) a b ∧ granted (patchState s a b) inst := by
  let p := s.readReg64 (.gpr dst) + 0#64
  have g : s.mem.canWrite p 8 = true := grant
  have pg : (s.mem.write8 a b).canWrite p 8 = true := by
    simpa only [Memory.canWrite, write8_allPerm] using g
  refine ⟨?_, pg⟩
  have eval (t : State) (valid : t.mem.canWrite (t.readReg64 (.gpr dst) + 0#64) 8 = true) :
      (program base).evalInst (.str .X64 x5 (.Offset (.gpr dst) 0)) t =
        (t.setMem (t.mem.write64 (t.readReg64 (.gpr dst) + 0#64) (t.readReg64 x5))).advancePC := by
    change (if !t.mem.canWrite (t.readReg64 (.gpr dst) + 0#64) 8 then _ else _) = _
    simp only [valid, Bool.not_true, Bool.false_eq_true, if_false]
    rfl
  rw [eval s g, eval (patchState s a b) pg]
  change (s.setMem ((s.mem.write8 a b).write64 p (s.readReg64 x5))).advancePC = _
  rw [write64_commute_patch s.mem p a (s.readReg64 x5) b (fun i h => apart i h.symm)]
  rfl

private theorem instruction_patch (base : Address) (s : State) (a : Address) (b : BitVec 8)
    (inst : Instr) (leaf : inst ∈ instructions) (grant : granted s inst)
    (apart : ∀ access, (observe s inst).2 = some access →
      ∀ i : Fin access.size, access.address + BitVec.ofNat 64 i.val ≠ a) :
    (program base).evalInst inst (patchState s a b) =
      patchState ((program base).evalInst inst s) a b ∧ granted (patchState s a b) inst := by
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at leaf
  rcases leaf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact load64_patch base s a b x5 0 1408 grant (apart _ rfl)
  · exact store_patch base s a b 1 grant (apart _ rfl)
  · exact load64_patch base s a b x5 0 1400 grant (apart _ rfl)
  · exact ⟨rfl, trivial⟩
  · exact store_patch base s a b 2 grant (apart _ rfl)
  · exact load64_patch base s a b x5 0 1392 grant (apart _ rfl)
  · exact store_patch base s a b 3 grant (apart _ rfl)
  · exact load64_patch base s a b x5 0 1416 grant (apart _ rfl)
  · exact store_patch base s a b 4 grant (apart _ rfl)
  · exact ⟨rfl, trivial⟩
  · exact ⟨rfl, trivial⟩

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

private theorem observe_patch (s : State) (inst : Instr) (a : Address) (b : BitVec 8) :
    observe (patchState s a b) inst = observe s inst := by
  cases inst <;> rfl

private theorem trace_patch {base : Address} {s t : State} {events : List Access}
    (run : FetchedTrace base events s t) (a : Address) (b : BitVec 8)
    (code : CodeApart a events) (data : DataApart a events) :
    FetchedTrace base events (patchState s a b) (patchState t a b) := by
  induction run with
  | done => exact .done _
  | @step site before next final rest loaded running grant effect tail ih =>
    let inst := instructions[site.val]!
    have leaf : inst ∈ instructions := by
      dsimp only [inst]
      rw [getElem!_pos instructions site.val (show site.val < instructions.length from site.isLt)]
      exact List.getElem_mem _
    have c := code (observe before inst) (List.Mem.head _)
    have d := data (observe before inst) (List.Mem.head _)
    obtain ⟨commute, allowed⟩ := instruction_patch base before a b inst leaf grant d
    have fetched := (fetch_patch (program base) before a b c).trans loaded
    have stepped : (program base).evalInst inst (patchState before a b) = patchState next a b :=
      commute.trans (congrArg (fun s => patchState s a b) effect)
    have later := ih (fun e he => code e (by simp [he])) (fun e he => data e (by simp [he]))
    have patched := FetchedTrace.step (site := site) fetched running allowed stepped later
    rw [observe_patch] at patched
    exact patched

private theorem trace_patches {base : Address} {s t : State} {events : List Access}
    (run : FetchedTrace base events s t) (writes : List PeerWrite)
    (code : ∀ w ∈ writes, CodeApart w.1 events)
    (data : ∀ w ∈ writes, DataApart w.1 events) :
    FetchedTrace base events (applyWrites s writes) (applyWrites t writes) := by
  induction writes generalizing s t with
  | nil => exact run
  | cons w tail ih =>
    apply ih (trace_patch run w.1 w.2 (code _ (by simp)) (data _ (by simp)))
    · intro z hz; exact code z (by simp [hz])
    · intro z hz; exact data z (by simp [hz])

private theorem peers_before {base : Address} {s t : State} {events : List Access}
    (writes : List PeerWrite)
    (code : ∀ w ∈ writes, CodeApart w.1 events)
    (data : ∀ w ∈ writes, DataApart w.1 events)
    (run : Interleaves base events (applyWrites s writes) t) :
    Interleaves base events s t := by
  induction writes generalizing s with
  | nil => exact run
  | cons w tail ih =>
    apply Interleaves.peer w.1 w.2 (code _ (by simp)) (data _ (by simp))
    apply ih
    · intro z hz; exact code z (by simp [hz])
    · intro z hz; exact data z (by simp [hz])
    · exact run

theorem fetched_schedule {base : Address} {s t : State} {events : List Access}
    (run : FetchedTrace base events s t)
    (slots : List (List PeerWrite)) (size : slots.length = events.length + 1)
    (code : ∀ w ∈ slots.flatten, CodeApart w.1 events)
    (data : ∀ w ∈ slots.flatten, DataApart w.1 events) :
    Interleaves base events s (applyWrites t slots.flatten) := by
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
        simpa using peers_before (base := base) (events := []) first
          (fun w member e impossible => by cases impossible)
          (fun w member e impossible => by cases impossible) (.done _)
  | cons event rest ih =>
    cases slots with
    | nil => simp at size
    | cons first later =>
      have laterSize : later.length = rest.length + 1 := by simpa using size
      have firstCode : ∀ w ∈ first, CodeApart w.1 (event :: rest) := by
        intro w hw; apply code; simp [hw]
      have firstData : ∀ w ∈ first, DataApart w.1 (event :: rest) := by
        intro w hw; apply data; simp [hw]
      have laterCode : ∀ w ∈ later.flatten, CodeApart w.1 rest := by
        intro w hw e he; apply code w <;> simp [hw, he]
      have laterData : ∀ w ∈ later.flatten, DataApart w.1 rest := by
        intro w hw e he; apply data w <;> simp [hw, he]
      have replay := trace_patches run first firstCode firstData
      cases replay with
      | step loaded running allowed effect tail =>
        have one := FetchedTrace.step loaded running allowed effect (.done _)
        have all := Interleaves.cpu one (ih tail later laterSize laterCode laterData)
        have combined := peers_before first firstCode firstData all
        simpa [applyWrites, List.flatten_cons, List.foldl_append] using combined

end Libp2p.McArgs.ARM64
