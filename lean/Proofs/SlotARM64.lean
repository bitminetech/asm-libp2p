import Proofs.SlotARM64Steps

namespace Libp2p.Slot.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (compareFlags compare_carry write64_outside ambient)

private theorem observeAt {base : Val} {s : State} (i : Fin 19)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val))
    (grant : permitted s instructions[i.val]) :
    ObservedStep base s (effect i s) (observation s instructions[i.val]) := by
  rw [← instruction_effect base i s grant]
  apply ObservedStep.exec i running _ grant
  rw [pc]
  exact fetch_instruction loaded i

theorem Retires.append {base : Val} {a b c : State} {first second : List Access}
    (left : Retires base first a b) (right : Retires base second b c) :
    Retires base (first ++ second) a c := by
  induction left with
  | done => exact right
  | next step _ ih => exact .next step (ih right)

private theorem write64_loaded {base p : BitVec 64} {m : Memory} (v : BitVec 64)
    (loaded : HasImage base m)
    (disjoint : ∀ (i : Fin 19) (j : Fin 4) (k : Fin 8),
      base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val ≠ p + BitVec.ofNat 64 k.val) :
    HasImage base (m.write64 p v) := by
  intro i
  obtain ⟨aligned, executable, word⟩ := loaded i
  have cell (j : Fin 4) := write64_outside m p
    (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val) v (disjoint i j)
  have h0 := cell 0
  have h1 := cell 1
  have h2 := cell 2
  have h3 := cell 3
  change (m.write64 p v).cells (base + BitVec.ofNat 64 (4 * i.val) + 0#64) = m.cells (base + BitVec.ofNat 64 (4 * i.val) + 0#64) at h0
  change (m.write64 p v).cells (base + BitVec.ofNat 64 (4 * i.val) + 1#64) = m.cells (base + BitVec.ofNat 64 (4 * i.val) + 1#64) at h1
  change (m.write64 p v).cells (base + BitVec.ofNat 64 (4 * i.val) + 2#64) = m.cells (base + BitVec.ofNat 64 (4 * i.val) + 2#64) at h2
  change (m.write64 p v).cells (base + BitVec.ofNat 64 (4 * i.val) + 3#64) = m.cells (base + BitVec.ofNat 64 (4 * i.val) + 3#64) at h3
  simp only [BitVec.add_zero, BitVec.add_assoc] at h0 h1 h2 h3
  exact ⟨aligned, by simpa [Memory.canExec, Memory.allPerm, Memory.perm, BitVec.add_assoc, h0, h1, h2, h3] using executable,
    by simpa [Memory.read32, Memory.read8, BitVec.add_assoc, h0, h1, h2, h3] using word⟩

private theorem preserve_code (base : BitVec 64) (s : State) {extent : Nat} {table : Table} (entry : Entry base s extent table) (v : BitVec 64) :
    HasImage base (s.mem.write64 (s.readReg64 x3) v) := by
  apply write64_loaded _ entry.loaded
  intro i j k
  let pos : Fin 76 := ⟨4 * i.val + j.val, by omega⟩
  have apart := Ne.symm (entry.codeSeparate k pos)
  simpa [pos, BitVec.ofNat_add, BitVec.add_assoc] using apart

private theorem bounded {table : Table} {extent : Nat} (valid : ValidTable extent table) (h : Val) :
    low32 h < countWord table ↔ Handle.index h < table.count := by
  rw [BitVec.lt_def, low32_nat, countWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (count_lt_word valid)]

private theorem header_grant {base : Val} {s : State} {extent : Nat} {table : Table}
    (entry : Entry base s extent table) (range : low32 (handle s) < countWord table) :
    s.mem.canRead (s.readReg64 .x0 + offsetWord table (handle s)) 8 = true := by
  have inside := (bounded entry.valid _).mp range
  have word : low32 (handle s) = BitVec.ofNat 64 (Handle.index (handle s)) := by
    rw [← low32_nat]; exact (BitVec.ofNat_toNat 64 _).symm
  rw [offsetWord, word, (recordOffset_word table entry.valid inside).1]
  exact entry.stateRead _ (record_range table entry.valid inside).2.2.1

def expect (base : Val) (s : State) (table : Table) (i : Nat) : Access :=
  eventAt base (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 x2) (s.readReg64 x3)
    (offsetWord table (handle s)) i

def initialStages (s : State) (table : Table) : State :=
  let a := effect 0 s
  let b := effect 1 a
  let c := effect 2 b
  let d := effect 3 c
  let e := effect 4 d
  if low32 (handle s) < countWord table then e.advancePC else e.setPC (e.pc + 44)

set_option maxRecDepth 4000 in
set_option linter.unusedSimpArgs false in
theorem first_loop {base : Val} {s : State} {extent : Nat} {table : Table}
    (entry : Entry base s extent table) :
    Retires base (beforeRange.map (expect base s table)) s (initialStages s table) := by
  let a := effect 0 s
  let b := effect 1 a
  let c := effect 2 b
  let d := effect 3 c
  let e := effect 4 d
  have desc := entry.descriptorRead 1
  have site0 := observeAt 0 entry.loaded entry.running
    (by rw [entry.pc]; exact (BitVec.add_zero _).symm)
    (by change s.mem.canRead (s.readReg64 x2 + 0#64) 8 = true
        rw [BitVec.add_zero]; exact entry.handleRead)
  have site1 := observeAt 1 (s := a) entry.loaded entry.running (by
    change s.pc + 4#64 = base + 4#64
    rw [entry.pc]) trivial
  have site2 := observeAt 2 (s := b) entry.loaded entry.running (by
    change s.pc + 4#64 + 4#64 = base + 8#64
    rw [entry.pc, BitVec.add_assoc]; rfl) desc
  have site3 := observeAt 3 (s := c) entry.loaded entry.running (by
    change s.pc + 4#64 + 4#64 + 4#64 = base + 12#64
    rw [entry.pc]; simp only [BitVec.add_assoc]; rfl) trivial
  have site4 := observeAt 4 (s := d) entry.loaded entry.running (by
    change s.pc + 4#64 + 4#64 + 4#64 + 4#64 = base + 16#64
    rw [entry.pc]; simp only [BitVec.add_assoc]; rfl) trivial
  have site5 := observeAt 5 (s := e) entry.loaded entry.running (by
    change s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = base + 20#64
    rw [entry.pc]; simp only [BitVec.add_assoc]; rfl) trivial
  have cleared : effect 5 e = initialStages s table := by
    change (if e.pstate.c then _ else _) = _
    have f : e.pstate = compareFlags (low32 (handle s)) (countWord table) := by
      change compareFlags (low32 (handle s)) (s.mem.read64 (s.readReg64 .x1 + 8)) = _
      rw [entry.descriptor1]
    rw [f, compare_carry]
    by_cases h : low32 (handle s) < countWord table
    · have n := Nat.not_le_of_gt (BitVec.lt_def.mp h)
      simp [initialStages, h, n, e, d, c, b, a]
    · have n := Nat.le_of_not_gt (fun g => h (BitVec.lt_def.mpr g))
      simp [initialStages, h, n, e, d, c, b, a]
  rw [← cleared]
  change Retires base (expect base s table 0 :: expect base s table 1 :: expect base s table 2 ::
    expect base s table 3 :: expect base s table 4 :: expect base s table 5 :: []) s _
  have pc (i : Nat) (q : State) : q.pc = s.pc + BitVec.ofNat 64 (4 * i) →
      q.pc = base + BitVec.ofNat 64 (4 * i) := by rw [entry.pc]; exact id
  have obs0 : observation s instructions[0] = expect base s table 0 := by
    change (s.pc, some (s.readReg64 x2 + 0#64, 8, false)) = (base + 0#64, _)
    rw [entry.pc, BitVec.add_zero, BitVec.add_zero]
  rw [← obs0]
  refine .next site0 ?_
  have obs1 : observation a instructions[1] = expect base s table 1 := by
    change (a.pc, none) = (base + 4#64, _)
    have hp := pc 1 a (by change s.pc + 4#64 = _; rfl)
    rw [hp]
  rw [← obs1]
  refine .next site1 ?_
  have obs2 : observation b instructions[2] = expect base s table 2 := by
    change (b.pc, some (s.readReg64 .x1 + 8#64, 8, false)) = (base + 8#64, _)
    have hp := pc 2 b (by change s.pc + 4#64 + 4#64 = _; simp only [BitVec.add_assoc]; rfl)
    rw [hp]
    rfl
  rw [← obs2]
  refine .next site2 ?_
  have obs3 : observation c instructions[3] = expect base s table 3 := by
    change (c.pc, none) = (base + 12#64, _)
    have hp := pc 3 c (by change s.pc + 4#64 + 4#64 + 4#64 = _; simp only [BitVec.add_assoc]; rfl)
    rw [hp]
  rw [← obs3]
  refine .next site3 ?_
  have obs4 : observation d instructions[4] = expect base s table 4 := by
    change (d.pc, none) = (base + 16#64, _)
    have hp := pc 4 d (by change s.pc + 4#64 + 4#64 + 4#64 + 4#64 = _; simp only [BitVec.add_assoc]; rfl)
    rw [hp]
  rw [← obs4]
  refine .next site4 ?_
  have obs5 : observation e instructions[5] = expect base s table 5 := by
    change (e.pc, none) = (base + 20#64, _)
    have hp := pc 5 e (by change s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = _; simp only [BitVec.add_assoc]; rfl)
    rw [hp]
  rw [← obs5]
  refine .next site5 ?_
  exact .done _


private theorem low_high (word : Val) : low32 (high32 word) = high32 word := by
  apply BitVec.eq_of_toNat_eq
  rw [low32_nat, Handle.index, high32_nat, Handle.generation]
  apply Nat.mod_eq_of_lt
  have h := word.isLt
  omega

def inRangeState (s : State) (table : Table) : State :=
  let q := (effect 4 (effect 3 (effect 2 (effect 1 (effect 0 s))))).advancePC
  let a := effect 6 q
  let b := effect 7 a
  let c := effect 8 b
  let d := effect 9 c
  let e := effect 10 d
  let f := effect 11 e
  if low32 (header s table) = high32 (handle s) then f.advancePC else f.setPC (f.pc + 16)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
set_option linter.unusedSimpArgs false in
theorem inRange_loop {base : Val} {s : State} {extent : Nat} {table : Table}
    (entry : Entry base s extent table) (range : low32 (handle s) < countWord table) :
    Retires base (inRange.map (expect base s table)) (initialStages s table) (inRangeState s table) := by
  let q := (effect 4 (effect 3 (effect 2 (effect 1 (effect 0 s))))).advancePC
  let a := effect 6 q
  let b := effect 7 a
  let c := effect 8 b
  let d := effect 9 c
  let e := effect 10 d
  let f := effect 11 e
  have qEq : initialStages s table = q := by simp [initialStages, range, q]
  rw [qEq]
  have offset : c.readReg64 x5 = offsetWord table (handle s) := by
    change s.mem.read64 (s.readReg64 .x1) +
      low32 (handle s) * s.mem.read64 (s.readReg64 .x1 + 16) = _
    rw [entry.descriptor0, entry.descriptor2]
    rfl
  have loadedHeader : d.readReg64 x6 = header s table := by
    change s.mem.read64 (s.readReg64 .x0 + c.readReg64 x5) = _
    rw [offset]
    rfl
  have choice : effect 12 f = inRangeState s table := by
    change (if !f.pstate.z then _ else _) =
      (if low32 (header s table) = high32 (handle s) then f.advancePC else f.setPC (f.pc + 16))
    have equalFlags : f.pstate.z = (low32 (header s table) == high32 (handle s)) := by
      change (compare32 (d.readReg64 x6) (high32 (handle s))).z = _
      rw [compare32_zero, loadedHeader, low_high]
    rw [equalFlags]
    by_cases h : low32 (header s table) = high32 (handle s) <;>
      simp [h]
  rw [← choice]
  have pc6 : q.pc = base + 24#64 := by
    change s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = _
    rw [entry.pc]
    simp only [BitVec.add_assoc]
    rfl
  have site6 := observeAt 6 (s := q) entry.loaded entry.running pc6 (entry.descriptorRead 2)
  have event6 : observation q instructions[6] = expect base s table 6 := by
    change (q.pc, some (s.readReg64 .x1 + 16#64, 8, false)) = _
    rw [pc6]
    rfl
  have pc7 : a.pc = base + 28#64 := by
    change s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = _
    rw [entry.pc]
    simp only [BitVec.add_assoc]
    rfl
  have site7 := observeAt 7 (s := a) entry.loaded entry.running pc7 (by change s.mem.canRead (s.readReg64 .x1 + 0#64) 8 = true; exact entry.descriptorRead 0)
  have event7 : observation a instructions[7] = expect base s table 7 := by
    change (a.pc, some (s.readReg64 .x1 + 0#64, 8, false)) = _
    rw [pc7]
    rw [BitVec.add_zero]
    rfl
  have pc8 : b.pc = base + 32#64 := by
    change s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = _
    rw [entry.pc]
    simp only [BitVec.add_assoc]
    rfl
  have site8 := observeAt 8 (s := b) entry.loaded entry.running pc8 (trivial)
  have event8 : observation b instructions[8] = expect base s table 8 := by
    change (b.pc, none) = _
    rw [pc8]
    rfl
  have pc9 : c.pc = base + 36#64 := by
    change s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = _
    rw [entry.pc]
    simp only [BitVec.add_assoc]
    rfl
  have site9 := observeAt 9 (s := c) entry.loaded entry.running pc9 (by change s.mem.canRead ((evalAddrMode c (.RegOffset .x0 x5 .UXTX 0)).1) 8 = true; simpa [evalAddrMode, extendVal, offset] using header_grant entry range)
  have event9 : observation c instructions[9] = expect base s table 9 := by
    change (c.pc, some ((evalAddrMode c (.RegOffset .x0 x5 .UXTX 0)).1, 8, false)) = _
    rw [pc9]
    simp [evalAddrMode, extendVal, expect, eventAt, offset]
    rfl
  have pc10 : d.pc = base + 40#64 := by
    change s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = _
    rw [entry.pc]
    simp only [BitVec.add_assoc]
    rfl
  have site10 := observeAt 10 (s := d) entry.loaded entry.running pc10 (trivial)
  have event10 : observation d instructions[10] = expect base s table 10 := by
    change (d.pc, none) = _
    rw [pc10]
    rfl
  have pc11 : e.pc = base + 44#64 := by
    change s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = _
    rw [entry.pc]
    simp only [BitVec.add_assoc]
    rfl
  have site11 := observeAt 11 (s := e) entry.loaded entry.running pc11 (trivial)
  have event11 : observation e instructions[11] = expect base s table 11 := by
    change (e.pc, none) = _
    rw [pc11]
    rfl
  have pc12 : f.pc = base + 48#64 := by
    change s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = _
    rw [entry.pc]
    simp only [BitVec.add_assoc]
    rfl
  have site12 := observeAt 12 (s := f) entry.loaded entry.running pc12 (trivial)
  have event12 : observation f instructions[12] = expect base s table 12 := by
    change (f.pc, none) = _
    rw [pc12]
    rfl
  change Retires base (expect base s table 6 :: expect base s table 7 :: expect base s table 8 :: expect base s table 9 :: expect base s table 10 :: expect base s table 11 :: expect base s table 12 :: []) q _
  rw [← event6]
  refine .next site6 ?_
  rw [← event7]
  refine .next site7 ?_
  rw [← event8]
  refine .next site8 ?_
  rw [← event9]
  refine .next site9 ?_
  rw [← event10]
  refine .next site10 ?_
  rw [← event11]
  refine .next site11 ?_
  rw [← event12]
  refine .next site12 ?_
  exact .done _

def liveCheck (s : State) (table : Table) : State :=
  let first := effect 13 (inRangeState s table)
  if high32 (header s table) = 0 then first.setPC (first.pc + 8)
    else effect 15 first.advancePC

def lookupState (s : State) (table : Table) : State :=
  if low32 (handle s) < countWord table then
    if low32 (header s table) = high32 (handle s) then liveCheck s table
    else inRangeState s table
  else initialStages s table

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
set_option linter.unusedSimpArgs false in
theorem liveCheck_retires {base : Val} {s : State} {extent : Nat} {table : Table}
    (entry : Entry base s extent table) (generation : low32 (header s table) = high32 (handle s)) :
    Retires base ((generationMatches ++ (if high32 (header s table) = 0 then [] else [15])).map (expect base s table)) (inRangeState s table) (liveCheck s table) := by
  let q := (effect 4 (effect 3 (effect 2 (effect 1 (effect 0 s))))).advancePC
  let a := effect 6 q
  let b := effect 7 a
  let c := effect 8 b
  let d := effect 9 c
  let e := effect 10 d
  let f := effect 11 e
  let g := f.advancePC
  let h := effect 13 g
  have beginEq : inRangeState s table = g := by
    change (if _ then f.advancePC else _) = _
    rw [if_pos generation]
  have pc13 : g.pc = base + 52#64 := by
    change s.pc + _ + _ + _ + _ + _ + _ + _ + _ + _ + _ + _ + _ + _ = _
    rw [entry.pc]
    simp only [BitVec.add_assoc]
    rfl
  have pc14 : h.pc = base + 56#64 := by
    change g.pc + 4#64 = _
    rw [pc13, BitVec.add_assoc]
    rfl
  have pc15 : h.advancePC.pc = base + 60#64 := by
    change h.pc + 4#64 = _
    rw [pc14, BitVec.add_assoc]
    rfl
  have loaded : d.readReg64 x6 = header s table := by
    change s.mem.read64 (s.readReg64 .x0 + (s.mem.read64 (s.readReg64 .x1) +
      low32 (handle s) * s.mem.read64 (s.readReg64 .x1 + 16))) = _
    rw [entry.descriptor0, entry.descriptor2]
    rfl
  have zero : h.readReg64 x6 = high32 (header s table) := by
    change high32 (d.readReg64 x6) = _
    rw [loaded]
  have site13 := observeAt 13 (s := g) entry.loaded entry.running pc13 trivial
  have site14 := observeAt 14 (s := h) entry.loaded entry.running pc14 trivial
  have site15 := observeAt 15 (s := h.advancePC) entry.loaded entry.running pc15 trivial
  have ev13 : observation g instructions[13] = expect base s table 13 := by
    change (g.pc, none) = _
    rw [pc13]
    rfl
  have ev14 : observation h instructions[14] = expect base s table 14 := by
    change (h.pc, none) = _
    rw [pc14]
    rfl
  have ev15 : observation h.advancePC instructions[15] = expect base s table 15 := by
    change (h.advancePC.pc, none) = _
    rw [pc15]
    rfl
  unfold liveCheck
  rw [beginEq]
  by_cases alive : high32 (header s table) = 0
  · simp only [alive, if_pos, generationMatches, List.cons_append, List.nil_append, List.map_cons, List.map_nil]
    have retired : effect 14 h = h.setPC (h.pc + 8) := by
      change (if h.readReg64 x6 = 0 then _ else _) = _
      rw [zero, if_pos alive]
    rw [retired] at site14
    rw [← ev13, ← ev14]
    exact .next site13 (.next site14 (.done _))
  · simp only [if_neg alive, generationMatches, List.cons_append, List.nil_append, List.map_cons, List.map_nil]
    have retired : effect 14 h = h.advancePC := by
      change (if h.readReg64 x6 = 0 then _ else _) = _
      rw [zero, if_neg alive]
    rw [retired] at site14
    rw [← ev13, ← ev14, ← ev15]
    exact .next site13 (.next site14 (.next site15 (.done _)))

theorem lookup_retires {base : Val} {s : State} {extent : Nat} {table : Table}
    (entry : Entry base s extent table) :
    Retires base ((beforeRange ++ (if low32 (handle s) < countWord table then
      inRange ++ (if low32 (header s table) = high32 (handle s) then generationMatches ++
        (if high32 (header s table) = 0 then [] else [15]) else []) else [])).map (expect base s table))
      s (lookupState s table) := by
  rw [List.map_append]
  apply (first_loop entry).append
  unfold lookupState
  split
  · rename_i below
    rw [List.map_append]
    apply (inRange_loop entry below).append
    split
    · exact liveCheck_retires entry (by assumption)
    · exact .done _
  · exact .done _

private theorem computed {base : Val} {s : State} {extent : Nat} {table : Table}
    (entry : Entry base s extent table) :
    (lookupState s table).readReg64 x7 = result s table := by
  have eq := lookup_word table entry.valid (headerAt s) (handle s)
  change (if low32 (handle s) < countWord table then
    if isLive (header s table) (handle s) then offsetWord table (handle s) else 0#64
    else 0#64) = result s table at eq
  rw [← eq]
  unfold lookupState
  split
  · rename_i range
    split
    · rename_i generation
      have stateEq : inRangeState s table =
          (effect 11 (effect 10 (effect 9 (effect 8 (effect 7 (effect 6
            ((effect 4 (effect 3 (effect 2 (effect 1 (effect 0 s))))).advancePC))))))).advancePC := by
        unfold inRangeState
        rw [if_pos generation]
      unfold liveCheck
      rw [stateEq]
      by_cases alive : high32 (header s table) = 0
      · rw [if_pos alive, if_neg (fun live => live.2 alive)]
        rfl
      · rw [if_neg alive, if_pos ⟨generation, alive⟩]
        change s.mem.read64 (s.readReg64 .x1) +
          low32 (handle s) * s.mem.read64 (s.readReg64 .x1 + 16) = _
        rw [entry.descriptor0, entry.descriptor2]
        rfl
    · rename_i generation
      unfold inRangeState
      rw [if_neg generation, if_neg (fun live => generation live.1)]
      rfl
  · rename_i range
    unfold initialStages
    rw [if_neg range]
    rfl

private structure Continued (initial now : State) (base : Val) : Prop where
  pc : now.pc = base + 64#64
  mem : now.mem = initial.mem
  resultPtr : now.readReg64 x3 = initial.readReg64 x3
  ret : now.readReg64 .lr = initial.readReg64 .lr
  sp : now.sp = initial.sp
  status : now.status = initial.status
  trace : now.trace = initial.trace
  ambient : ambient now = ambient initial

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem continued {base : Val} {s : State} {extent : Nat} {table : Table}
    (entry : Entry base s extent table) : Continued s (lookupState s table) base := by
  unfold lookupState
  split
  · split
    · rename_i range generation
      unfold liveCheck inRangeState
      rw [if_pos generation]
      split
      · refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        change s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 +
          4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 8#64 = _
        rw [entry.pc]; simp only [BitVec.add_assoc]; rfl
      · refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        change s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 +
          4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = _
        rw [entry.pc]; simp only [BitVec.add_assoc]; rfl
    · rename_i range generation
      unfold inRangeState
      rw [if_neg generation]
      refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      change s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 +
        4#64 + 4#64 + 4#64 + 4#64 + 16#64 = _
      rw [entry.pc]; simp only [BitVec.add_assoc]; rfl
  · rename_i range
    unfold initialStages
    rw [if_neg range]
    refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    change s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 44#64 = _
    rw [entry.pc]; simp only [BitVec.add_assoc]; rfl

def finalState (s : State) (table : Table) : State :=
  effect 18 (effect 17 (effect 16 (lookupState s table)))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem refinement {base : Val} {s : State} {extent : Nat} {table : Table}
    (entry : Entry base s extent table) :
    let final := finalState s table
    Retires base (trace base s table) s final ∧ final.readReg64 .x0 = 0 ∧
      final.pc = s.readReg64 .lr ∧ final.sp = s.sp ∧ final.status = s.status ∧
      final.trace = s.trace ∧ final.mem = referenceMemory s table ∧ ambient final = ambient s := by
  let q := lookupState s table
  let a := effect 16 q
  let b := effect 17 a
  have fields := continued entry
  have value := computed entry
  have written : a.mem = referenceMemory s table := by
    change q.mem.write64 (q.readReg64 x3) (q.readReg64 x7) = _
    rw [fields.mem, fields.resultPtr, value]
    rfl
  have code : HasImage base a.mem := by
    rw [written]
    exact preserve_code base s entry _
  have live : q.status = .Running := fields.status.trans entry.running
  have pc17 : a.pc = base + 68#64 := by
    change q.pc + 4#64 = _
    rw [fields.pc, BitVec.add_assoc]; rfl
  have pc18 : b.pc = base + 72#64 := by
    change a.pc + 4#64 = _
    rw [pc17, BitVec.add_assoc]; rfl
  have site16 := observeAt 16 (s := q) (fields.mem ▸ entry.loaded) live fields.pc (by
    change q.mem.canWrite (q.readReg64 x3 + 0#64) 8 = true
    rw [BitVec.add_zero, fields.mem, fields.resultPtr]
    exact entry.outputWrite)
  have site17 := observeAt 17 (s := a) code live pc17 trivial
  have site18 := observeAt 18 (s := b) code live pc18 trivial
  have ev16 : observation q instructions[16] = expect base s table 16 := by
    change (q.pc, some (q.readReg64 x3 + 0#64, 8, true)) = _
    rw [fields.pc, fields.resultPtr, BitVec.add_zero]
    rfl
  have ev17 : observation a instructions[17] = expect base s table 17 := by
    change (a.pc, none) = _
    rw [pc17]
    rfl
  have ev18 : observation b instructions[18] = expect base s table 18 := by
    change (b.pc, none) = _
    rw [pc18]
    rfl
  refine ⟨?_, rfl, fields.ret, fields.sp, fields.status, fields.trace, written, fields.ambient⟩
  unfold trace path
  rw [List.map_append]
  apply (lookup_retires entry).append
  change Retires base (expect base s table 16 :: expect base s table 17 :: expect base s table 18 :: []) q _
  rw [← ev16, ← ev17, ← ev18]
  exact .next site16 (.next site17 (.next site18 (.done _)))

end Libp2p.Slot.ARM64
