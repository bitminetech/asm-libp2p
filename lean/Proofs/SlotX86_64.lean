import Requirements.SlotX86_64
import Proofs.SlotReference
import Proofs.SlotX86_64Steps
import Proofs.VarintLengthX86_64Concurrency

namespace Libp2p.Slot.X86_64
open X86
open Libp2p.VarintLength.X86_64 (writeN_outside may_readN ambient)

private theorem low_idem (x : Val) : low32 (low32 x) = low32 x := by
  unfold low32
  rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]

private theorem low_high (x : Val) : low32 (high32 x) = high32 x := by
  apply BitVec.eq_of_toNat_eq
  rw [low32_nat, Handle.index, high32_nat, Handle.generation]
  apply Nat.mod_eq_of_lt
  have h := x.isLt
  omega

private theorem observeAt {base : Val} {s : Cpu} (i : Fin 17)
    (loaded : ImageLoaded base s.mem) (running : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 offsets[i.val])
    (skip : canonical (base + 44) = true)
    (ret : i.val = 16 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    ObservedStep base s (effect i s) (observation s instructions[i.val]) := by
  have decoded := fetch_site base s i.val i.isLt loaded pc
  rw [getElem!_pos instructions i.val i.isLt] at decoded
  have target (member : i.val ∈ [4, 10, 12]) :
      canonical (s.rip + 2#64 + (if i.val = 4 then 30 else if i.val = 10 then 9 else 3)) = true := by
    obtain ⟨i, bound⟩ := i
    change i ∈ [4, 10, 12] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with h | h | h
    all_goals
      subst i
      rw [pc]
      simp only [BitVec.add_assoc]
      exact skip
  rw [← instruction_effect i s running target ret]
  exact .exec i running decoded

theorem Retires.append {base : Val} {a b c : Cpu} {first second : List Event}
    (left : Retires base first a b) (right : Retires base second b c) :
    Retires base (first ++ second) a c := by
  induction left with
  | done => exact right
  | next step _ ih => exact .next step (ih right)

def prefixCompare (s : Cpu) : Cpu := effect 3 (effect 2 (effect 1 (effect 0 s)))

def rangeState (s : Cpu) (table : Table) : Cpu :=
  let q := prefixCompare s
  if low32 (handle s) < countWord table then advanced q 2 else q.setRip (q.rip + 2 + 30)

private theorem range_branch {base : Val} {s : Cpu} {extent : Nat} {table : Table}
    (entry : Entry base s extent table) : effect 4 (prefixCompare s) = rangeState s table := by
  let q := prefixCompare s
  let p := effect 2 (effect 1 (effect 0 s))
  have index : p.regs.r9 = low32 (handle s) := by
    change ((effect 0 s).setReg .d .r9 (Value.trunc .d (handle s))).regs.get .r9 = _
    rw [writtenDouble, trunc_double, low_idem]
  have flag : Cc.eval .ae q.flags = !decide (low32 (handle s) < countWord table) := by
    change Cc.eval .ae (compare p .q p.regs.r9 (s.mem.readSize .q (s.regs.rsi + 8)) 4).flags = _
    rw [compare_aboveEq, index, entry.descriptor1]
  change (if Cc.eval .ae q.flags then _ else _) = _
  rw [flag]
  change _ = (if low32 (handle s) < countWord table then advanced q 2 else q.setRip (q.rip + 2 + 30))
  by_cases inside : low32 (handle s) < countWord table <;> simp [inside] <;> rfl

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
theorem prefix_retires {base : Val} {s : Cpu} {extent : Nat} {table : Table}
    (entry : Entry base s extent table) :
    Retires base (beforeRange.map (expect base s table)) s (rangeState s table) := by
  let a := effect 0 s
  let b := effect 1 a
  let c := effect 2 b
  let d := effect 3 c
  have branch := range_branch entry
  change effect 4 d = _ at branch
  rw [← branch]
  have pc0 : s.rip = base + 0#64 := by
    change s.rip = _
    rw [entry.pc]
    exact (BitVec.add_zero _).symm
  have site0 := observeAt 0 (s := s) entry.loaded entry.running pc0 entry.skipCanonical (fun h => False.elim ((by decide : 0 ≠ 16) h))
  have event0 : observation s instructions[0] = expect base s table 0 := by
    change (s.rip, [(false, s.regs.rdx + 0#64 + 0#64, 8)]) = _
    rw [pc0]
    simp only [BitVec.add_zero]
    change (base, _) = (base + 0#64, _)
    rw [BitVec.add_zero]
  have pc1 : a.rip = base + 3#64 := by
    change s.rip + 3#64 = _
    rw [entry.pc]
  have site1 := observeAt 1 (s := a) entry.loaded entry.running pc1 entry.skipCanonical (fun h => False.elim ((by decide : 1 ≠ 16) h))
  have event1 : observation a instructions[1] = expect base s table 1 := by
    change (a.rip, []) = _
    rw [pc1]
    rfl
  have pc2 : b.rip = base + 6#64 := by
    change s.rip + 3#64 + 3#64 = _
    rw [entry.pc]
    simp only [BitVec.add_assoc]
    rfl
  have site2 := observeAt 2 (s := b) entry.loaded entry.running pc2 entry.skipCanonical (fun h => False.elim ((by decide : 2 ≠ 16) h))
  have event2 : observation b instructions[2] = expect base s table 2 := by
    change (b.rip, []) = _
    rw [pc2]
    rfl
  have pc3 : c.rip = base + 8#64 := by
    change s.rip + 3#64 + 3#64 + 2#64 = _
    rw [entry.pc]
    simp only [BitVec.add_assoc]
    rfl
  have site3 := observeAt 3 (s := c) entry.loaded entry.running pc3 entry.skipCanonical (fun h => False.elim ((by decide : 3 ≠ 16) h))
  have event3 : observation c instructions[3] = expect base s table 3 := by
    change (c.rip, [(false, s.regs.rsi + 0#64 + 8#64, 8)]) = _
    rw [pc3]
    simp only [BitVec.add_zero]
    rfl
  have pc4 : d.rip = base + 12#64 := by
    change s.rip + 3#64 + 3#64 + 2#64 + 4#64 = _
    rw [entry.pc]
    simp only [BitVec.add_assoc]
    rfl
  have site4 := observeAt 4 (s := d) entry.loaded entry.running pc4 entry.skipCanonical (fun h => False.elim ((by decide : 4 ≠ 16) h))
  have event4 : observation d instructions[4] = expect base s table 4 := by
    change (d.rip, []) = _
    rw [pc4]
    rfl
  change Retires base (expect base s table 0 :: expect base s table 1 :: expect base s table 2 :: expect base s table 3 :: expect base s table 4 :: []) s _
  rw [← event0]
  refine .next site0 ?_
  rw [← event1]
  refine .next site1 ?_
  rw [← event2]
  refine .next site2 ?_
  rw [← event3]
  refine .next site3 ?_
  rw [← event4]
  refine .next site4 ?_
  exact .done _


def beforeGeneration (s : Cpu) : Cpu :=
  let q := advanced (prefixCompare s) 2
  let a := effect 5 q
  let b := effect 6 a
  let c := effect 7 b
  let d := effect 8 c
  effect 9 d

def generationState (s : Cpu) (table : Table) : Cpu :=
  let q := beforeGeneration s
  if low32 (header s table) = high32 (handle s) then advanced q 2
  else q.setRip (q.rip + 2 + 9)

private theorem computedOffset {base : Val} {s : Cpu} {extent : Nat} {table : Table}
    (entry : Entry base s extent table) :
    (effect 6 (effect 5 (advanced (prefixCompare s) 2))).regs.r9 = offsetWord table (handle s) := by
  have idx : (advanced (prefixCompare s) 2).regs.r9 = low32 (handle s) := by
    change ((effect 0 s).setReg .d .r9 (Value.trunc .d (handle s))).regs.get .r9 = _
    rw [writtenDouble, trunc_double, low_idem]
  change ((advanced (prefixCompare s) 2).regs.r9 * s.mem.readSize .q (s.regs.rsi + 16)) +
    s.mem.readSize .q s.regs.rsi = _
  rw [idx, entry.descriptor0, entry.descriptor2, BitVec.add_comm]
  rfl

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem indexed_retires {base : Val} {s : Cpu} {extent : Nat} {table : Table}
    (entry : Entry base s extent table) (range : low32 (handle s) < countWord table) :
    Retires base (indexed.map (expect base s table)) (rangeState s table) (generationState s table) := by
  let q := advanced (prefixCompare s) 2
  let a := effect 5 q
  let b := effect 6 a
  let c := effect 7 b
  let d := effect 8 c
  let e := effect 9 d
  have qEq : rangeState s table = q := by
    change (if _ then q else _) = q
    rw [if_pos range]
  rw [qEq]
  have offset : b.regs.r9 = _ := computedOffset entry
  have loadedHeader : d.regs.r10 = header s table := by
    change s.mem.readSize .q (s.regs.rdi + b.regs.r9) = _
    rw [offset]
    rfl
  have choice : effect 10 e = generationState s table := by
    change (if Cc.eval .ne e.flags then _ else _) = _
    have flag : Cc.eval .ne e.flags = !(low32 (header s table) == high32 (handle s)) := by
      change Cc.eval .ne (compare d .d (Value.trunc .d d.regs.r10)
        (Value.trunc .d (high32 (handle s))) 3).flags = _
      rw [compare_ne, loadedHeader, trunc_double, trunc_double, low_idem, low_high, low_high]
    rw [flag]
    change _ = (if low32 (header s table) = high32 (handle s) then advanced e 2 else e.setRip (e.rip + 2 + 9))
    by_cases h : low32 (header s table) = high32 (handle s) <;> simp [h] <;> rfl
  rw [← choice]
  have pc5 : q.rip = base + 14#64 := by
    change s.rip + 3#64 + 3#64 + 2#64 + 4#64 + 2#64 = _
    rw [entry.pc]
    simp only [BitVec.add_assoc]
    rfl
  have site5 := observeAt 5 (s := q) entry.loaded entry.running pc5 entry.skipCanonical
    (fun h => False.elim ((by decide : 5 ≠ 16) h))
  have event5 : observation q instructions[5] = expect base s table 5 := by
    change (q.rip, [(false, s.regs.rsi + 0#64 + 16#64, 8)]) = _
    rw [pc5]
    simp only [BitVec.add_zero]
    rfl
  have pc6 : a.rip = base + 19#64 := by
    change s.rip + 3#64 + 3#64 + 2#64 + 4#64 + 2#64 + 5#64 = _
    rw [entry.pc]
    simp only [BitVec.add_assoc]
    rfl
  have site6 := observeAt 6 (s := a) entry.loaded entry.running pc6 entry.skipCanonical
    (fun h => False.elim ((by decide : 6 ≠ 16) h))
  have event6 : observation a instructions[6] = expect base s table 6 := by
    change (a.rip, [(false, s.regs.rsi + 0#64 + 0#64, 8)]) = _
    rw [pc6]
    simp only [BitVec.add_zero]
    rfl
  have pc7 : b.rip = base + 22#64 := by
    change s.rip + 3#64 + 3#64 + 2#64 + 4#64 + 2#64 + 5#64 + 3#64 = _
    rw [entry.pc]
    simp only [BitVec.add_assoc]
    rfl
  have site7 := observeAt 7 (s := b) entry.loaded entry.running pc7 entry.skipCanonical
    (fun h => False.elim ((by decide : 7 ≠ 16) h))
  have event7 : observation b instructions[7] = expect base s table 7 := by
    change (b.rip, [(false, s.regs.rdi + b.regs.r9 * Scale.s1.toVal + 0#64, 8)]) = _
    rw [pc7]
    rw [offset]
    change (_, [(false, s.regs.rdi + offsetWord table (handle s) * 1#64 + 0#64, 8)]) = _
    rw [BitVec.mul_one, BitVec.add_zero]
    rfl
  have pc8 : c.rip = base + 26#64 := by
    change s.rip + 3#64 + 3#64 + 2#64 + 4#64 + 2#64 + 5#64 + 3#64 + 4#64 = _
    rw [entry.pc]
    simp only [BitVec.add_assoc]
    rfl
  have site8 := observeAt 8 (s := c) entry.loaded entry.running pc8 entry.skipCanonical
    (fun h => False.elim ((by decide : 8 ≠ 16) h))
  have event8 : observation c instructions[8] = expect base s table 8 := by
    change (c.rip, []) = _
    rw [pc8]
    rfl
  have pc9 : d.rip = base + 30#64 := by
    change s.rip + 3#64 + 3#64 + 2#64 + 4#64 + 2#64 + 5#64 + 3#64 + 4#64 + 4#64 = _
    rw [entry.pc]
    simp only [BitVec.add_assoc]
    rfl
  have site9 := observeAt 9 (s := d) entry.loaded entry.running pc9 entry.skipCanonical
    (fun h => False.elim ((by decide : 9 ≠ 16) h))
  have event9 : observation d instructions[9] = expect base s table 9 := by
    change (d.rip, []) = _
    rw [pc9]
    rfl
  have pc10 : e.rip = base + 33#64 := by
    change s.rip + 3#64 + 3#64 + 2#64 + 4#64 + 2#64 + 5#64 + 3#64 + 4#64 + 4#64 + 3#64 = _
    rw [entry.pc]
    simp only [BitVec.add_assoc]
    rfl
  have site10 := observeAt 10 (s := e) entry.loaded entry.running pc10 entry.skipCanonical
    (fun h => False.elim ((by decide : 10 ≠ 16) h))
  have event10 : observation e instructions[10] = expect base s table 10 := by
    change (e.rip, []) = _
    rw [pc10]
    rfl
  change Retires base (expect base s table 5 :: expect base s table 6 :: expect base s table 7 :: expect base s table 8 :: expect base s table 9 :: expect base s table 10 :: []) q _
  rw [← event5]
  refine .next site5 ?_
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
  exact .done _

def liveState (s : Cpu) (table : Table) : Cpu :=
  let q := effect 11 (advanced (beforeGeneration s) 2)
  if high32 (header s table) = 0 then q.setRip (q.rip + 2 + 3) else effect 13 (advanced q 2)

private theorem generation_target {s : Cpu} {table : Table}
    (generation : low32 (header s table) = high32 (handle s)) :
    generationState s table = advanced (beforeGeneration s) 2 := by
  unfold generationState
  rw [if_pos generation]

private theorem headerReg {base : Val} {s : Cpu} {extent : Nat} {table : Table}
    (entry : Entry base s extent table) : (beforeGeneration s).regs.r10 = header s table := by
  change s.mem.readSize .q (s.regs.rdi +
    (effect 6 (effect 5 (advanced (prefixCompare s) 2))).regs.r9) = _
  rw [computedOffset entry]
  rfl

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem matched_retires {base : Val} {s : Cpu} {extent : Nat} {table : Table}
    (entry : Entry base s extent table) (generation : low32 (header s table) = high32 (handle s)) :
    Retires base ((matched ++ (if high32 (header s table) = 0 then [] else [13])).map (expect base s table))
      (generationState s table) (liveState s table) := by
  let q := advanced (beforeGeneration s) 2
  let a := effect 11 q
  let b := advanced a 2
  rw [generation_target generation]
  have choice : effect 12 a = if high32 (header s table) = 0 then a.setRip (a.rip + 2 + 3) else b := by
    change (if Cc.eval .e (shiftRight32 q .r10).flags then _ else _) = _
    rw [shifted_zero, show q.regs.get .r10 = (beforeGeneration s).regs.r10 from rfl, headerReg entry]
    by_cases h : high32 (header s table) = 0 <;> simp [h] <;> rfl
  have pc11 : q.rip = base + 35#64 := by
    change s.rip + 3#64 + 3#64 + 2#64 + 4#64 + 2#64 + 5#64 + 3#64 + 4#64 + 4#64 + 3#64 + 2#64 = _
    rw [entry.pc]
    simp only [BitVec.add_assoc]; rfl
  have pc12 : a.rip = base + 39#64 := by
    change q.rip + 4#64 = _
    rw [pc11, BitVec.add_assoc]; rfl
  have pc13 : b.rip = base + 41#64 := by
    change a.rip + 2#64 = _
    rw [pc12, BitVec.add_assoc]; rfl
  have site11 := observeAt 11 (s := q) entry.loaded entry.running pc11 entry.skipCanonical
    (fun h => False.elim ((by decide : 11 ≠ 16) h))
  have site12 := observeAt 12 (s := a) entry.loaded entry.running pc12 entry.skipCanonical
    (fun h => False.elim ((by decide : 12 ≠ 16) h))
  have site13 := observeAt 13 (s := b) entry.loaded entry.running pc13 entry.skipCanonical
    (fun h => False.elim ((by decide : 13 ≠ 16) h))
  have ev11 : observation q instructions[11] = expect base s table 11 := by
    change (q.rip, []) = _
    rw [pc11]; rfl
  have ev12 : observation a instructions[12] = expect base s table 12 := by
    change (a.rip, []) = _
    rw [pc12]; rfl
  have ev13 : observation b instructions[13] = expect base s table 13 := by
    change (b.rip, []) = _
    rw [pc13]; rfl
  change Retires base ((matched ++ (if high32 (header s table) = 0 then [] else [13])).map (expect base s table)) q _
  unfold liveState
  by_cases live : high32 (header s table) = 0
  · have done : effect 12 a = a.setRip (a.rip + 2 + 3) := by rw [choice, if_pos live]
    rw [done] at site12
    simp only [if_pos live, matched, List.cons_append, List.nil_append, List.map_cons, List.map_nil]
    rw [← ev11, ← ev12]
    exact .next site11 (.next site12 (.done _))
  · have done : effect 12 a = b := by rw [choice, if_neg live]
    rw [done] at site12
    simp only [if_neg live, matched, List.cons_append, List.nil_append, List.map_cons, List.map_nil]
    rw [← ev11, ← ev12, ← ev13]
    exact .next site11 (.next site12 (.next site13 (.done _)))

def lookupState (s : Cpu) (table : Table) : Cpu :=
  if low32 (handle s) < countWord table then
    if low32 (header s table) = high32 (handle s) then liveState s table
    else generationState s table
  else rangeState s table

theorem lookup_retires {base : Val} {s : Cpu} {extent : Nat} {table : Table}
    (entry : Entry base s extent table) :
    Retires base ((beforeRange ++ (if low32 (handle s) < countWord table then
      indexed ++ (if low32 (header s table) = high32 (handle s) then matched ++
        (if high32 (header s table) = 0 then [] else [13]) else []) else [])).map (expect base s table))
      s (lookupState s table) := by
  rw [List.map_append]
  apply (prefix_retires entry).append
  unfold lookupState
  split
  · rename_i below
    rw [List.map_append]
    apply (indexed_retires entry below).append
    split
    · exact matched_retires entry (by assumption)
    · exact .done _
  · exact .done _

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem computed {base : Val} {s : Cpu} {extent : Nat} {table : Table}
    (entry : Entry base s extent table) : (lookupState s table).regs.rax = result s table := by
  have eq := lookup_word table entry.valid (headerAt s) (handle s)
  change (if low32 (handle s) < countWord table then
    if isLive (header s table) (handle s) then offsetWord table (handle s) else 0#64
    else 0#64) = result s table at eq
  rw [← eq]
  unfold lookupState
  split
  · split
    · rename_i generation
      unfold liveState
      by_cases live : high32 (header s table) = 0
      · rw [if_pos live, if_neg (fun h => h.2 live)]
        rfl
      · rw [if_neg live, if_pos ⟨generation, live⟩]
        change (effect 6 (effect 5 (advanced (prefixCompare s) 2))).regs.r9 = _
        exact computedOffset (s := s) entry
    · rename_i generation
      unfold generationState
      rw [if_neg generation, if_neg (fun h => generation h.1)]
      rfl
  · rename_i range
    unfold rangeState
    rw [if_neg range]
    rfl

private structure Continued (initial now : Cpu) (base : Val) : Prop where
  pc : now.rip = base + 44#64
  mem : now.mem = initial.mem
  resultPtr : now.regs.rcx = initial.regs.rcx
  sp : now.regs.rsp = initial.regs.rsp
  live : now.ms = initial.ms
  ambient : ambient now = ambient initial
  oracle : now.oracle.bits = initial.oracle.bits
  registers : ∀ r : GPR, r ∉ ([.rax, .r8, .r9, .r10] : List GPR) →
    now.regs.get r = initial.regs.get r

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3500000 in
private theorem continued {base : Val} {s : Cpu} {extent : Nat} {table : Table}
    (entry : Entry base s extent table) : Continued s (lookupState s table) base := by
  unfold lookupState
  split
  · split
    · unfold liveState
      split
      · refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
        · change s.rip + 3#64 + 3#64 + 2#64 + 4#64 + 2#64 + 5#64 + 3#64 +
            4#64 + 4#64 + 3#64 + 2#64 + 4#64 + 2#64 + 3#64 = _
          rw [entry.pc]; simp only [BitVec.add_assoc]; rfl
        · intro r keep
          cases r <;> first | rfl | simp at keep
      · refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
        · change s.rip + 3#64 + 3#64 + 2#64 + 4#64 + 2#64 + 5#64 + 3#64 +
            4#64 + 4#64 + 3#64 + 2#64 + 4#64 + 2#64 + 3#64 = _
          rw [entry.pc]; simp only [BitVec.add_assoc]; rfl
        · intro r keep
          cases r <;> first | rfl | simp at keep
    · rename_i range generation
      unfold generationState
      rw [if_neg generation]
      refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
      · change s.rip + 3#64 + 3#64 + 2#64 + 4#64 + 2#64 + 5#64 + 3#64 +
          4#64 + 4#64 + 3#64 + 2#64 + 9#64 = _
        rw [entry.pc]; simp only [BitVec.add_assoc]; rfl
      · intro r keep
        cases r <;> first | rfl | simp at keep
  · rename_i range
    unfold rangeState
    rw [if_neg range]
    refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    · change s.rip + 3#64 + 3#64 + 2#64 + 4#64 + 2#64 + 30#64 = _
      rw [entry.pc]; simp only [BitVec.add_assoc]; rfl
    · intro r keep
      cases r <;> first | rfl | simp at keep

private theorem writeLeavesImage {base : Val} {s : Cpu} {extent : Nat} {table : Table}
    (entry : Entry base s extent table) (v : Val) : ImageLoaded base (s.mem.writeSize .q s.regs.rcx v) := by
  unfold ImageLoaded at *
  rw [← entry.loaded]
  unfold memoryImage
  apply List.map_congr_left
  intro i member
  have inside : i < image.length := List.mem_range.mp member
  rw [Mem.writeSize, Size.bytes, writeN_outside _ _ _ _ 8]
  intro j jInside hit
  exact entry.codeSeparate ⟨j, jInside⟩ ⟨i, inside⟩ hit.symm

private theorem writeLeavesReturn {base : Val} {s : Cpu} {extent : Nat} {table : Table}
    (entry : Entry base s extent table) (v : Val) :
    (s.mem.writeSize .q s.regs.rcx v).readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
  apply may_readN
  intro i inside
  rw [Mem.writeSize, Size.bytes, writeN_outside _ _ _ _ 8]
  intro j jInside hit
  exact entry.stackSeparate ⟨j, jInside⟩ ⟨i, inside⟩ hit.symm

def finalState (s : Cpu) (table : Table) : Cpu := effect 16 (effect 15 (effect 14 (lookupState s table)))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3500000 in
theorem refinement {base : Val} {s : Cpu} {extent : Nat} {table : Table}
    (entry : Entry base s extent table) :
    let final := finalState s table
    Retires base (trace base s table) s final ∧ final.regs.rax = 0 ∧
      final.rip = s.mem.readSize .q s.regs.rsp ∧ final.regs.rsp = s.regs.rsp + 8 ∧
      final.ms = none ∧ final.mem = referenceMemory s table ∧ ambient final = ambient s ∧
      final.oracle.bits = s.oracle.bits ∧
      (∀ r : GPR, r ∉ ([.rax, .r8, .r9, .r10, .rsp] : List GPR) → final.regs.get r = s.regs.get r) := by
  let q := lookupState s table
  let a := effect 14 q
  let b := effect 15 a
  have fields := continued entry
  have value := computed entry
  have written : a.mem = referenceMemory s table := by
    change q.mem.writeSize .q q.regs.rcx q.regs.rax = _
    rw [fields.mem, fields.resultPtr, value]
    rfl
  have code : ImageLoaded base a.mem := by
    rw [written]; exact writeLeavesImage entry _
  have live : q.ms = none := fields.live.trans entry.running
  have pc15 : a.rip = base + 47#64 := by
    change q.rip + 3#64 = _
    rw [fields.pc, BitVec.add_assoc]; rfl
  have pc16 : b.rip = base + 49#64 := by
    change a.rip + 2#64 = _
    rw [pc15, BitVec.add_assoc]; rfl
  have ret : b.mem.readSize .q b.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    change a.mem.readSize .q q.regs.rsp = _
    rw [written, fields.sp]
    exact writeLeavesReturn entry _
  have site14 := observeAt 14 (s := q) (fields.mem ▸ entry.loaded) live fields.pc entry.skipCanonical
    (fun h => False.elim ((by decide : 14 ≠ 16) h))
  have site15 := observeAt 15 (s := a) code live pc15 entry.skipCanonical
    (fun h => False.elim ((by decide : 15 ≠ 16) h))
  have site16 := observeAt 16 (s := b) code live pc16 entry.skipCanonical (fun _ => ret.symm ▸ entry.returnCanonical)
  have ev14 : observation q instructions[14] = expect base s table 14 := by
    change (q.rip, [(true, q.regs.rcx + 0#64 + 0#64, 8)]) = _
    rw [fields.pc, fields.resultPtr]; simp only [BitVec.add_zero]; rfl
  have ev15 : observation a instructions[15] = expect base s table 15 := by
    change (a.rip, []) = _
    rw [pc15]; rfl
  have ev16 : observation b instructions[16] = expect base s table 16 := by
    change (b.rip, [(false, q.regs.rsp, 8)]) = _
    rw [pc16, fields.sp]; rfl
  refine ⟨?_, rfl, ret, ?_, live, written, fields.ambient, fields.oracle, ?_⟩
  · unfold trace path
    rw [List.map_append]
    apply (lookup_retires entry).append
    change Retires base (expect base s table 14 :: expect base s table 15 :: expect base s table 16 :: []) q _
    rw [← ev14, ← ev15, ← ev16]
    exact .next site14 (.next site15 (.next site16 (.done _)))
  · change q.regs.rsp + 8 = _
    rw [fields.sp]
  · intro r keep
    have original := fields.registers r (by
      intro member
      exact keep (by simp_all))
    cases r <;> first | exact original | simp at keep

end Libp2p.Slot.X86_64
