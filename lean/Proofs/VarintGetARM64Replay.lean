import Proofs.VarintGetARM64Concurrency

namespace Libp2p.VarintGet.ARM64

open Arm64

abbrev Site := Fin 31

def stepAt (base : Word) (site : Site) (s : State) : State :=
  (program base).evalInst instructions[site.val] s

def eventAt (site : Site) (s : State) : Event :=
  (s.pc, dataAccesses s instructions[site.val])

def ValidAt (base : Word) (site : Site) (s : State) : Prop :=
  HasImage base s.mem ∧ s.status = .Running ∧
    s.pc = base + BitVec.ofNat 64 (4 * site.val) ∧
    ∀ access ∈ (eventAt site s).2, accessGranted s access

def ValidPath (base : Word) : List Site → State → Prop
  | [], _ => True
  | site :: rest, s => ValidAt base site s ∧ ValidPath base rest (stepAt base site s)

def replay (base : Word) : List Site → State → State × List Event
  | [], s => (s, [])
  | site :: rest, s =>
    let tail := replay base rest (stepAt base site s)
    (tail.1, eventAt site s :: tail.2)

theorem validPath_run (base : Word) (sites : List Site) (s : State)
    (valid : ValidPath base sites s) :
    Run (program base) s (replay base sites s).2 (replay base sites s).1 := by
  induction sites generalizing s with
  | nil => exact .done _
  | cons site rest ih =>
    rcases valid with ⟨⟨loaded, running, pc, grant⟩, remaining⟩
    exact .next (observed_at site loaded running pc grant) (ih _ remaining)

theorem validPath_append (base : Word) (front tail : List Site) (s : State) :
    ValidPath base (front ++ tail) s ↔
      ValidPath base front s ∧ ValidPath base tail (replay base front s).1 := by
  induction front generalizing s with
  | nil => simp [ValidPath, replay]
  | cons site rest ih =>
    simp only [List.cons_append, ValidPath, replay, ih, and_assoc]

theorem replay_append (base : Word) (front tail : List Site) (s : State) :
    replay base (front ++ tail) s =
      let first := replay base front s
      let last := replay base tail first.1
      (last.1, first.2 ++ last.2) := by
  induction front generalizing s with
  | nil => rfl
  | cons site rest ih => simp only [List.cons_append, replay, ih]

theorem replay_pcs (base : Word) (sites : List Site) (s : State)
    (valid : ValidPath base sites s) :
    (replay base sites s).2.map Prod.fst =
      sites.map (fun site => base + BitVec.ofNat 64 (4 * site.val)) := by
  induction sites generalizing s with
  | nil => rfl
  | cons site rest ih =>
    rcases valid with ⟨⟨_, _, pc, _⟩, remaining⟩
    simp only [replay, List.map_cons, eventAt, pc, ih _ remaining]

def entrySites : List Site := [0, 1, 2, 3, 4]

def afterOriginal (s : State) : State :=
  (s.writeReg64 (.gpr 8) (s.mem.read64 (s.readReg64 .x1 + 8))).advancePC

def afterStaged (s : State) : State :=
  ((afterOriginal s).writeReg64 .x1 (s.mem.read64 (s.readReg64 .x1))).advancePC

def withZero (s : State) (r : Reg) : State := (s.writeReg64 r 0).advancePC

def loopStart (s : State) : State :=
  withZero (withZero (withZero (afterStaged s) .x3) (.gpr 4)) (.gpr 5)

private theorem entry_original (base : Word) (s : State)
    (grant : s.mem.canRead (s.readReg64 .x1 + 8) 8 = true) :
    stepAt base 0 s = afterOriginal s := by
  change (program base).evalInst (.ldr .W64 .X64 false (.gpr 8) (.Offset .x1 8)) s = _
  exact load_extent base s 8 _ grant

private theorem entry_staged (base : Word) (s : State)
    (grant : s.mem.canRead (s.readReg64 .x1) 8 = true) :
    stepAt base 1 (afterOriginal s) = afterStaged s := by
  have permitted : (afterOriginal s).mem.canRead ((afterOriginal s).readReg64 .x1 + 0#64) 8 = true := by
    simp only [BitVec.add_zero]
    exact grant
  change (program base).evalInst (.ldr .W64 .X64 false .x1 (.Offset .x1 0#64)) (afterOriginal s) = _
  rw [load_extent base (afterOriginal s) 0#64 .x1 permitted, BitVec.add_zero]
  rfl

private theorem entry_clear_count (base : Word) (s : State) : stepAt base 2 s = withZero s .x3 := rfl
private theorem entry_clear_shift (base : Word) (s : State) : stepAt base 3 s = withZero s (.gpr 4) := rfl
private theorem entry_clear_value (base : Word) (s : State) : stepAt base 4 s = withZero s (.gpr 5) := rfl

theorem entry_replay (base : Word) (s : State)
    (original : s.mem.canRead (s.readReg64 .x1 + 8) 8 = true)
    (extent : s.mem.canRead (s.readReg64 .x1) 8 = true) :
    (replay base entrySites s).1 = loopStart s := by
  simp only [entrySites, replay, entry_original _ _ original, entry_staged _ _ extent,
    entry_clear_count, entry_clear_shift, entry_clear_value, loopStart]

private theorem entry_pc1 (pc : Word) : pc + 4 = pc + 4#64 := rfl
private theorem entry_pc2 (pc : Word) : pc + 4 + 4 = pc + 8#64 := by simp only [BitVec.add_assoc] <;> rfl
private theorem entry_pc3 (pc : Word) : pc + 4 + 4 + 4 = pc + 12#64 := by simp only [BitVec.add_assoc] <;> rfl
private theorem entry_pc4 (pc : Word) : pc + 4 + 4 + 4 + 4 = pc + 16#64 := by simp only [BitVec.add_assoc] <;> rfl

theorem entry_valid (base : Word) (s : State)
    (loaded : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base)
    (original : s.mem.canRead (s.readReg64 .x1 + 8) 8 = true)
    (extent : s.mem.canRead (s.readReg64 .x1) 8 = true) :
    ValidPath base entrySites s := by
  simp only [entrySites, ValidPath, entry_original _ _ original, entry_staged _ _ extent,
    entry_clear_count, entry_clear_shift]
  refine ⟨⟨loaded, running, ?_, ?_⟩, ⟨loaded, running, ?_, ?_⟩,
    ⟨loaded, running, ?_, ?_⟩, ⟨loaded, running, ?_, ?_⟩, ⟨loaded, running, ?_, ?_⟩, trivial⟩
  · change s.pc = base + 0#64
    simpa using pc
  · intro access h
    have same : (eventAt 0 s).2 = [⟨s.readReg64 .x1 + 8, 8, false⟩] := rfl
    rw [same, List.mem_singleton] at h
    subst access
    exact original
  · change s.pc + 4 = base + 4#64
    rw [pc, entry_pc1]
  · intro access h
    have same : (eventAt 1 (afterOriginal s)).2 = [⟨s.readReg64 .x1 + 0#64, 8, false⟩] := rfl
    rw [same, List.mem_singleton] at h
    subst access
    simpa only [accessGranted, Bool.false_eq_true, if_false, BitVec.add_zero] using extent
  · change s.pc + 4 + 4 = base + 8#64
    rw [pc, entry_pc2]
  · intro access h
    exact False.elim (List.not_mem_nil (a := access) h)
  · change s.pc + 4 + 4 + 4 = base + 12#64
    rw [pc, entry_pc3]
  · intro access h
    exact False.elim (List.not_mem_nil (a := access) h)
  · change s.pc + 4 + 4 + 4 + 4 = base + 16#64
    rw [pc, entry_pc4]
  · intro access h
    exact False.elim (List.not_mem_nil (a := access) h)

private def compared (s : State) : State :=
  (s.setPState (Libp2p.VarintPut.ARM64.compareFlags (s.readReg64 .x3) (s.readReg64 .x1))).advancePC

private theorem compare_at (base : Word) (s : State) : stepAt base 5 s = compared s := by
  exact compare_extent base s

private theorem bounds_at (base : Word) (s : State) :
    stepAt base 6 (compared s) =
      if (s.readReg64 .x1).toNat ≤ (s.readReg64 .x3).toNat then
        (compared s).setPC ((compared s).pc + 80) else (compared s).advancePC := by
  exact branch_extent base (compared s) (s.readReg64 .x3) (s.readReg64 .x1) rfl

def afterBounds (s : State) : State := (compared s).advancePC

def prefixLoad (s : State) : State :=
  (s.writeReg64 (.gpr 6) ((s.mem.read8 (s.readReg64 .x0 + s.readReg64 .x3)).zeroExtend 64)).advancePC

def afterIndex (s : State) : State :=
  (s.writeReg64 .x3 (s.readReg64 .x3 + 1)).advancePC

def afterTest (s : State) : State :=
  (s.setPState (Libp2p.VarintPut.ARM64.compareFlags (s.readReg64 .x3) 10)).advancePC

def dispatchTenth (s : State) : State :=
  if s.readReg64 .x3 = 10 then (afterTest s).setPC ((afterTest s).pc + 28)
  else (afterTest s).advancePC

private theorem prefix_at (base : Word) (s : State)
    (grant : s.mem.canRead (s.readReg64 .x0 + s.readReg64 .x3) 1 = true) :
    stepAt base 7 s = prefixLoad s := load_group base s grant

private theorem increment_at (base : Word) (s : State) :
    stepAt base 8 s = afterIndex s := step_add_imm base s .x3 .x3 1

private theorem test_at (base : Word) (s : State) :
    stepAt base 9 s = afterTest s := compare_imm base s .x3 10

private theorem dispatch_at (base : Word) (s : State) :
    stepAt base 10 (afterTest s) = dispatchTenth s := by
  exact branch_eq base (afterTest s) (s.readReg64 .x3) 10 28 rfl

def readSites : List Site := [5, 6, 7, 8, 9, 10]

theorem read_replay (base : Word) (s : State)
    (inside : (s.readReg64 .x3).toNat < (s.readReg64 .x1).toNat)
    (grant : s.mem.canRead (s.readReg64 .x0 + s.readReg64 .x3) 1 = true) :
    (replay base readSites s).1 =
      dispatchTenth (afterIndex (prefixLoad (afterBounds s))) := by
  have enabled : stepAt base 6 (compared s) = afterBounds s := by
    rw [bounds_at, if_neg (by omega)]
    rfl
  have readable : (afterBounds s).mem.canRead
      ((afterBounds s).readReg64 .x0 + (afterBounds s).readReg64 .x3) 1 = true := grant
  simp only [readSites, replay, compare_at, enabled, prefix_at _ _ readable, increment_at, test_at,
    dispatch_at]

private theorem next_pc (pc : Word) (a b : BitVec 64) :
    pc = a + b → pc + 4 = a + (b + 4) := by
  intro h
  rw [h, BitVec.add_assoc]

theorem read_valid (base : Word) (s : State)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 20)
    (inside : (s.readReg64 .x3).toNat < (s.readReg64 .x1).toNat)
    (grant : s.mem.canRead (s.readReg64 .x0 + s.readReg64 .x3) 1 = true) :
    ValidPath base readSites s := by
  have enabled : stepAt base 6 (compared s) = afterBounds s := by
    rw [bounds_at, if_neg (by omega)]
    rfl
  have readable : (afterBounds s).mem.canRead
      ((afterBounds s).readReg64 .x0 + (afterBounds s).readReg64 .x3) 1 = true := grant
  have pc1 := next_pc s.pc base 20 pc
  have pc2 := next_pc _ base 24 pc1
  have pc3 := next_pc _ base 28 pc2
  have pc4 := next_pc _ base 32 pc3
  have pc5 := next_pc _ base 36 pc4
  simp only [readSites, ValidPath, compare_at, enabled, prefix_at _ _ readable, increment_at, test_at]
  refine ⟨⟨loaded, running, pc, ?_⟩, ⟨loaded, running, pc1, ?_⟩,
    ⟨loaded, running, pc2, ?_⟩, ⟨loaded, running, pc3, ?_⟩,
    ⟨loaded, running, pc4, ?_⟩, ⟨loaded, running, pc5, ?_⟩, trivial⟩
  · intro access h
    exact False.elim (List.not_mem_nil (a := access) h)
  · intro access h
    exact False.elim (List.not_mem_nil (a := access) h)
  · intro access h
    have same : (eventAt 7 (afterBounds s)).2 =
        [⟨s.readReg64 .x0 + s.readReg64 .x3, 1, false⟩] := by
      change ([⟨(evalAddrMode (afterBounds s) (.RegOffset .x0 .x3 .UXTX 0)).1, 1, false⟩] : List Access) = _
      simp [evalAddrMode, extendVal]
      rfl
    rw [same, List.mem_singleton] at h
    subst access
    exact grant
  · intro access h
    exact False.elim (List.not_mem_nil (a := access) h)
  · intro access h
    exact False.elim (List.not_mem_nil (a := access) h)
  · intro access h
    exact False.elim (List.not_mem_nil (a := access) h)

theorem read_effect (base : Word) (s : State) (pc : s.pc = base + 20)
    (inside : (s.readReg64 .x3).toNat < (s.readReg64 .x1).toNat)
    (grant : s.mem.canRead (s.readReg64 .x0 + s.readReg64 .x3) 1 = true) :
    let t := (replay base readSites s).1
    t.mem = s.mem ∧ t.status = s.status ∧ t.sp = s.sp ∧
    t.readReg64 .x0 = s.readReg64 .x0 ∧ t.readReg64 .x1 = s.readReg64 .x1 ∧
    t.readReg64 .x2 = s.readReg64 .x2 ∧ t.readReg64 .x3 = s.readReg64 .x3 + 1 ∧
    t.readReg64 (.gpr 4) = s.readReg64 (.gpr 4) ∧ t.readReg64 (.gpr 5) = s.readReg64 (.gpr 5) ∧
    t.readReg64 (.gpr 6) = (s.mem.read8 (s.readReg64 .x0 + s.readReg64 .x3)).zeroExtend 64 ∧
    t.readReg64 (.gpr 8) = s.readReg64 (.gpr 8) ∧ t.readReg64 .lr = s.readReg64 .lr ∧
    t.pc = base + (if s.readReg64 .x3 + 1 = 10 then 68 else 44) := by
  rw [read_replay base s inside grant]
  unfold dispatchTenth
  have final (pos distance : Word) :
      pos + 20 + 4 + 4 + 4 + 4 + 4 + distance = pos + (40 + distance) := by
    rw [← BitVec.add_assoc pos 40 distance]
    have h : pos + 20 + 4 + 4 + 4 + 4 + 4 = pos + 40 := by
      simp only [BitVec.add_assoc] <;> rfl
    rw [h]
  by_cases tenth : s.readReg64 .x3 + 1 = 10
  · rw [if_pos (show (afterIndex (prefixLoad (afterBounds s))).readReg64 .x3 = 10 from tenth)]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    change s.pc + 4 + 4 + 4 + 4 + 4 + 28 = _
    rw [pc, if_pos tenth]
    exact final base 28
  · rw [if_neg (show ¬ (afterIndex (prefixLoad (afterBounds s))).readReg64 .x3 = 10 from tenth)]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    change s.pc + 4 + 4 + 4 + 4 + 4 + 4 = _
    rw [pc, if_neg tenth]
    exact final base 4

def emptySites : List Site := [5, 6, 26, 27]

def emptyState (s : State) : State :=
  withZero (withZero ((compared s).setPC ((compared s).pc + 80)) (.gpr 5)) .x3

private theorem empty_at (base : Word) (s : State)
    (exhausted : (s.readReg64 .x1).toNat ≤ (s.readReg64 .x3).toNat) :
    stepAt base 6 (compared s) = (compared s).setPC ((compared s).pc + 80) := by
  rw [bounds_at, if_pos exhausted]

private theorem empty_value (base : Word) (s : State) :
    stepAt base 26 s = withZero s (.gpr 5) := rfl

private theorem empty_count (base : Word) (s : State) :
    stepAt base 27 s = withZero s .x3 := rfl

theorem empty_replay (base : Word) (s : State)
    (exhausted : (s.readReg64 .x1).toNat ≤ (s.readReg64 .x3).toNat) :
    (replay base emptySites s).1 = emptyState s := by
  simp only [emptySites, replay, compare_at, empty_at _ _ exhausted, empty_value, empty_count, emptyState]

theorem empty_valid (base : Word) (s : State)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 20)
    (exhausted : (s.readReg64 .x1).toNat ≤ (s.readReg64 .x3).toNat) :
    ValidPath base emptySites s := by
  have pc1 := next_pc s.pc base 20 pc
  have plus (a b d : Word) (h : a = base + b) : a + d = base + (b + d) := by
    rw [h, BitVec.add_assoc]
  have pc2 := plus _ 24 80 pc1
  have pc3 := next_pc _ base 104 pc2
  simp only [emptySites, ValidPath, compare_at, empty_at _ _ exhausted, empty_value]
  refine ⟨⟨loaded, running, pc, ?_⟩, ⟨loaded, running, pc1, ?_⟩,
    ⟨loaded, running, pc2, ?_⟩, ⟨loaded, running, pc3, ?_⟩, trivial⟩
  all_goals
    intro access h
    exact False.elim (List.not_mem_nil (a := access) h)

theorem empty_result (base : Word) (s : State) (pc : s.pc = base + 20)
    (exhausted : (s.readReg64 .x1).toNat ≤ (s.readReg64 .x3).toNat) :
    let t := (replay base emptySites s).1
    t.readReg64 (.gpr 5) = 0 ∧ t.readReg64 .x3 = 0 ∧ t.mem = s.mem ∧
      t.status = s.status ∧ t.sp = s.sp ∧ t.readReg64 .x2 = s.readReg64 .x2 ∧
      t.readReg64 .lr = s.readReg64 .lr ∧ t.pc = base + 112 := by
  rw [empty_replay base s exhausted]
  have final (pos : Word) : pos + 20 + 4 + 80 + 4 + 4 = pos + 112 := by simp only [BitVec.add_assoc] <;> rfl
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  change s.pc + 4 + 80 + 4 + 4 = _
  rw [pc]
  exact final base

def groupSites : List Site := [11, 12, 13, 14, 15]

theorem group_valid (base : Word) (s : State) (index : Nat) (byte : UInt8)
    (loaded : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 44)
    (value : s.readReg64 (.gpr 6) = byte.toBitVec.zeroExtend 64)
    (shift : s.readReg64 (.gpr 4) = BitVec.ofNat 64 (7 * index)) (small : index < 9) :
    ValidPath base groupSites s := by
  have masked : stepAt base 11 s =
      (s.writeReg64 (.gpr 7) (lowGroup byte)).advancePC := step_mask base s byte value
  let maskedState := (s.writeReg64 (.gpr 7) (lowGroup byte)).advancePC
  have shifted : stepAt base 12 maskedState =
      (maskedState.writeReg64 (.gpr 7) (lowGroup byte <<< (7 * index))).advancePC :=
    step_shift base maskedState index (lowGroup byte) rfl shift small
  let shiftedState := (maskedState.writeReg64 (.gpr 7) (lowGroup byte <<< (7 * index))).advancePC
  have added : stepAt base 13 shiftedState =
      (shiftedState.writeReg64 (.gpr 5)
        (shiftedState.readReg64 (.gpr 5) + shiftedState.readReg64 (.gpr 7))).advancePC :=
    step_add_reg base shiftedState (.gpr 5) (.gpr 5) (.gpr 7)
  let addedState := (shiftedState.writeReg64 (.gpr 5)
    (shiftedState.readReg64 (.gpr 5) + shiftedState.readReg64 (.gpr 7))).advancePC
  have advanced : stepAt base 14 addedState =
      (addedState.writeReg64 (.gpr 4) (addedState.readReg64 (.gpr 4) + 7)).advancePC :=
    step_add_imm base addedState (.gpr 4) (.gpr 4) 7
  have pc1 := next_pc s.pc base 44 pc
  have pc2 := next_pc _ base 48 pc1
  have pc3 := next_pc _ base 52 pc2
  have pc4 := next_pc _ base 56 pc3
  simp only [groupSites, ValidPath]
  rw [masked]
  change ValidAt base 11 s ∧ ValidAt base 12 maskedState ∧
    (ValidAt base 13 (stepAt base 12 maskedState) ∧
     ValidAt base 14 (stepAt base 13 (stepAt base 12 maskedState)) ∧
     ValidAt base 15 (stepAt base 14 (stepAt base 13 (stepAt base 12 maskedState))) ∧ True)
  rw [shifted]
  change ValidAt base 11 s ∧ ValidAt base 12 maskedState ∧ ValidAt base 13 shiftedState ∧
    ValidAt base 14 (stepAt base 13 shiftedState) ∧
    ValidAt base 15 (stepAt base 14 (stepAt base 13 shiftedState)) ∧ True
  rw [added]
  change ValidAt base 11 s ∧ ValidAt base 12 maskedState ∧ ValidAt base 13 shiftedState ∧
    ValidAt base 14 addedState ∧ ValidAt base 15 (stepAt base 14 addedState) ∧ True
  rw [advanced]
  refine ⟨⟨loaded, running, pc, ?_⟩, ⟨loaded, running, pc1, ?_⟩,
    ⟨loaded, running, pc2, ?_⟩, ⟨loaded, running, pc3, ?_⟩, ⟨loaded, running, pc4, ?_⟩, trivial⟩
  all_goals
    intro access h
    exact False.elim (List.not_mem_nil (a := access) h)

theorem group_replay (base : Word) (s : State) (byte : UInt8) (index : Nat)
    (value : s.readReg64 (.gpr 6) = byte.toBitVec.zeroExtend 64)
    (shift : s.readReg64 (.gpr 4) = BitVec.ofNat 64 (7 * index)) (small : index < 9) :
    (replay base groupSites s).1 =
      if byte.toNat < 128 then (accumulate base s).advancePC
      else (accumulate base s).setPC ((accumulate base s).pc - 40) := by
  have b := (accumulate_effect base s index byte value shift small).2.2.1.trans value
  change (program base).evalInst (.tbz .W32 true (.gpr 6) 7 (-40)) (accumulate base s) = _
  exact branch_group base (accumulate base s) byte b

def memoryForm : Instr → Bool
  | .ldr _ .B8 _ _ _ | .ldr _ .X64 _ _ _ | .stp .W64 _ _ _ => true
  | _ => false

private theorem dataAccesses_quiet (s : State) (instr : Instr)
    (quiet : memoryForm instr = false) : dataAccesses s instr = [] := by
  cases instr with
  | ldr width size signed target mode =>
    cases size <;> simp_all [dataAccesses, memoryForm]
  | stp width first second mode =>
    cases width <;> simp_all [dataAccesses, memoryForm]
  | _ => rfl

theorem site_quiet (s : State) (site : Site) (quiet : site.val ∉ [0, 1, 7, 28]) :
    (eventAt site s).2 = [] := by
  have exactSites : ∀ number : Site, memoryForm instructions[number.val] = true ↔
      number.val ∈ [0, 1, 7, 28] := by decide +kernel
  have off : memoryForm instructions[site.val] = false := by
    have notTrue : memoryForm instructions[site.val] ≠ true := fun h => quiet ((exactSites site).mp h)
    exact Bool.eq_false_iff.mpr notTrue
  exact dataAccesses_quiet s _ off

def accesses (trace : List Event) : List Access := trace.flatMap Prod.snd

theorem accesses_append (base : Word) (front tail : List Site) (s : State) :
    accesses (replay base (front ++ tail) s).2 =
      accesses (replay base front s).2 ++ accesses (replay base tail (replay base front s).1).2 := by
  rw [replay_append]
  exact List.flatMap_append

theorem quiet_replay (base : Word) (sites : List Site) (s : State)
    (quiet : ∀ site ∈ sites, site.val ∉ [0, 1, 7, 28]) :
    accesses (replay base sites s).2 = [] := by
  induction sites generalizing s with
  | nil => rfl
  | cons site rest ih =>
    simp only [accesses, replay, List.flatMap_cons, site_quiet s site (quiet site (by simp)),
      List.nil_append]
    exact ih _ (fun i h => quiet i (by simp [h]))

private theorem byte_event (s : State) :
    (eventAt 7 (afterBounds s)).2 = [⟨s.readReg64 .x0 + s.readReg64 .x3, 1, false⟩] := by
  change ([⟨(evalAddrMode (afterBounds s) (.RegOffset .x0 .x3 .UXTX 0)).1, 1, false⟩] : List Access) = _
  simp [evalAddrMode, extendVal]
  rfl

theorem read_accesses (base : Word) (s : State)
    (inside : (s.readReg64 .x3).toNat < (s.readReg64 .x1).toNat) :
    accesses (replay base readSites s).2 = [⟨s.readReg64 .x0 + s.readReg64 .x3, 1, false⟩] := by
  have enabled : stepAt base 6 (compared s) = afterBounds s := by
    rw [bounds_at, if_neg (by omega)]
    rfl
  calc
    _ = accesses (replay base [7, 8, 9, 10] (afterBounds s)).2 := by
      unfold accesses
      simp only [readSites, replay, List.flatMap_cons, compare_at, enabled]
      rfl
    _ = [⟨s.readReg64 .x0 + s.readReg64 .x3, 1, false⟩] := by
      change (eventAt 7 (afterBounds s)).2 ++
        accesses (replay base [8, 9, 10] (stepAt base 7 (afterBounds s))).2 = _
      rw [byte_event, quiet_replay]
      · rfl
      · decide

theorem entry_accesses (base : Word) (s : State)
    (original : s.mem.canRead (s.readReg64 .x1 + 8) 8 = true) :
    accesses (replay base entrySites s).2 =
      [⟨s.readReg64 .x1 + 8, 8, false⟩, ⟨s.readReg64 .x1, 8, false⟩] := by
  have first : (eventAt 0 s).2 = [⟨s.readReg64 .x1 + 8, 8, false⟩] := rfl
  have second : (eventAt 1 (afterOriginal s)).2 = [⟨s.readReg64 .x1 + 0#64, 8, false⟩] := rfl
  change (eventAt 0 s).2 ++ (eventAt 1 (stepAt base 0 s)).2 ++
    accesses (replay base [2, 3, 4] (stepAt base 1 (stepAt base 0 s))).2 = _
  rw [entry_original _ _ original, first, second, quiet_replay]
  · simp only [BitVec.add_zero]
    rfl
  · decide

end Libp2p.VarintGet.ARM64
