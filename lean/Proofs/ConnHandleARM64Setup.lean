import Proofs.ConnHandleARM64Prefix
import Proofs.ConnHandleReference

namespace Libp2p.ConnHandle.ARM64

open Arm64
open Handle.ARM64 (x2 x3 load store write)
open MplexHeader (Span Disjoint subspan)
open MplexHeader.ARM64 (sp_alignment)

variable [placement : Placement]

/-- Normal forms for the caller's states through the actual branch. -/
def setupState (base : Val) (s : State) (i : Nat) : State :=
  if i = 0 then s else
  let p := s.writeReg64 .sp (frame s)
  let p := if 2 ≤ i then p.writeReg64 .x29 (frame s) else p
  let p := if 3 ≤ i then p.writeReg64 x3
    (if i ≤ 4 then saved s 2 else if i ≤ 6 then saved s 3 else if i = 7 then 0x1fb2
      else if i = 8 then 0xb1fb1fb2 else 0x1b1fb1fb2) else p
  let p := if 11 ≤ i then p.writeReg64 .x1 (slot s 2) else p
  let p := if 12 ≤ i then p.writeReg64 .lr (site base 12) else p
  let mem := spent s (if i ≤ 3 then 2 else if i ≤ 5 then 3 else if i ≤ 9 then 4 else 5)
  (p.setMem mem).setPC (if 12 ≤ i then leaf base else site base i)

omit placement in
private theorem write_status (s : State) (r : Reg) (v : Val) :
    (s.writeReg64 r v).status = s.status := by cases r <;> rfl

omit placement in
private theorem status_ite (c : Prop) [Decidable c] (a b : State) :
    (if c then a else b).status = (if c then a.status else b.status) := by split <;> rfl

theorem setup_status (base : Val) (s : State) (i : Nat) :
    (setupState base s i).status = s.status := by
  have h (p : State) (m : Memory) (pc : Val) :
      ((p.setMem m).setPC pc).status = p.status := rfl
  simp only [setupState, h, status_ite, write_status, ite_self]

def setupTrace (base : Val) (s : State) : List Access :=
  (List.range 12).map fun i =>
    (site base i, match i with
      | 0 => [(slot s 0, 8, true), (slot s 1, 8, true)]
      | 2 => [(input s, 8, false)]
      | 3 => [(slot s 2, 8, true)]
      | 4 => [(node s + 1296#64, 8, false)]
      | 5 => [(slot s 3, 8, true)]
      | 9 => [(slot s 4, 8, true)]
      | _ => [])

theorem observeAt {base : Val} {s t : State} {event : Access} (i : Nat)
    (bound : i < 14)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = site base i) (permit : granted s instructions[i]!)
    (effect : (program base).evalInst instructions[i]! s = t)
    (observation : observed s instructions[i]! = event) : Step base s t event := by
  subst t event
  apply Step.caller
  refine .exec ⟨i, bound⟩ running pc ?_ permit
  rw [pc]
  exact fetch image ⟨i, bound⟩

theorem table_read {base : Val} {s : State} {extent : Nat} {pick : Selection extent}
    (entry : Entry base s extent pick) :
    s.mem.canRead (node s + 1296#64) 8 = true := by
  have fit := pick.valid.fits
  have fixed := pick.valid.fixed
  exact entry.stateRead 1296 (by omega)

private theorem table_preserved {base : Val} {s : State} {extent : Nat} {pick : Selection extent}
    (entry : Entry base s extent pick) (k : Nat) :
    (spent s k).read64 (node s + 1296#64) = s.mem.read64 (node s + 1296#64) := by
  have fit := pick.valid.fits
  have fixed := pick.valid.fixed
  exact ((spent_agree s k entry.stateFrame).subspan
    (offset := 1296) (size := 8) (by omega)).read64

omit placement in
private theorem spent2 (s : State) : spent s 2 = spill s (spill s s.mem 0) 1 := by
  simp only [spent, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil]
omit placement in
private theorem spent3 (s : State) : spent s 3 = spill s (spent s 2) 2 := by
  simp only [spent, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil]
omit placement in
private theorem spent4 (s : State) : spent s 4 = spill s (spent s 3) 3 := by
  simp only [spent, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil]
omit placement in
private theorem spent5 (s : State) : spent s 5 = spill s (spent s 4) 4 := by
  simp only [spent, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil]

omit placement in
private theorem slot0 (s : State) : slot s 0 = frame s := by
  change frame s + 0#64 = frame s
  exact BitVec.add_zero _
omit placement in
private theorem slot1 (s : State) : slot s 1 = frame s + 8#64 := rfl
omit placement in
private theorem slot2 (s : State) : slot s 2 = frame s + 16#64 := rfl
omit placement in
private theorem slot3 (s : State) : slot s 3 = frame s + 24#64 := rfl
omit placement in
private theorem slot4 (s : State) : slot s 4 = frame s + 32#64 := rfl

attribute [local irreducible] spent
attribute [local simp] slot0 slot1 slot2 slot3 slot4

attribute [local simp] State.readReg64 State.writeReg64 State.advancePC State.setMem State.setPC
attribute [local simp] RegFile.read RegFile.write

private theorem align (base : Val) (s : State) (aligned : s.sp.toNat % 16 = 0) : ∀ i : Nat, 0 < i → (setupState base s i).spAligned = true := by
  intro i hi
  apply (sp_alignment _).mpr
  have spEq : (setupState base s i).sp = frame s := by
    unfold setupState
    simp only [Nat.ne_of_gt hi, if_false]
    split <;> split <;> split <;> split <;> rfl
  rw [spEq]
  exact stack_aligned s aligned

private theorem wc {base : Val} {s : State} {extent : Nat} {pick : Selection extent}
    (entry : Entry base s extent pick) (k : Nat) (i : StackWord) :
    (spent s k).canWrite (slot s i) 8 = true :=
  (spent_canWrite s k _ _).trans (entry.stackWrite i)

private theorem rd {base : Val} {s : State} {extent : Nat} {pick : Selection extent}
    (entry : Entry base s extent pick) (k : Nat) : (spent s k).canRead (input s) 8 = true :=
  spent_canRead s k _ _ entry.inputRead

private theorem rt {base : Val} {s : State} {extent : Nat} {pick : Selection extent}
    (entry : Entry base s extent pick) (k : Nat) :
    (spent s k).canRead (node s + 1296#64) 8 = true :=
  spent_canRead s k _ _ (table_read entry)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 600000 in
set_option linter.unusedSimpArgs false in
private theorem step0 {base : Val} {s : State} {extent : Nat} {pick : Selection extent}
    (entry : Entry base s extent pick) :
    Step base s (setupState base s 1) (site base 0,
      [(slot s 0, 8, true), (slot s 1, 8, true)]) := by
  have w0 : s.mem.canWrite (frame s) 8 = true := by simpa using entry.stackWrite 0
  have w1 : s.mem.canWrite (frame s + 8#64) 8 = true := entry.stackWrite 1
  apply observeAt 0 (by decide) entry.wrapper entry.running (by simpa [site] using entry.entryPC)
  · as_aux_lemma =>
      refine ⟨?_, fun _ => (sp_alignment s).mpr entry.alignedStack⟩
      intro a n w h
      change (a,n,w) ∈ [(s.sp + 18446744073709551568#64, 8, true),
        (s.sp + 18446744073709551568#64 + 8#64, 8, true)] at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact w0
      · exact w1
  · as_aux_lemma =>
      rw [spill_return base s ((sp_alignment s).mpr entry.alignedStack) w0 w1]
      simp [setupState, spent2, spill, saved, site, entry.entryPC]
  · as_aux_lemma =>
      simp [observed, instructions, evalAddrMode, frame, site, entry.entryPC]

omit placement in
private theorem write_frame_generic (s : State) (m : Memory) (pc v : Val) :
    write ((s.setMem m).setPC pc) .x29 v =
      ((s.writeReg64 .x29 v).setMem m).setPC (pc + 4#64) := rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 600000 in
set_option linter.unusedSimpArgs false in
private theorem step1 {base : Val} {s : State} {extent : Nat} {pick : Selection extent}
      (entry : Entry base s extent pick) :
      Step base (setupState base s 1) (setupState base s 2) (site base 1, []) := by
  refine observeAt 1 (by decide) ?_ ?_ ?_ ?_ ?_ ?_
  · as_aux_lemma =>
      exact spent_loaded entry 2
  · as_aux_lemma =>
      rw [setup_status]
      exact entry.running
  · as_aux_lemma =>
      rfl
  · as_aux_lemma =>
      simp [granted, observed, instructions]
  · as_aux_lemma =>
      rw [set_frame]
      simp only [setupState, Nat.reduceLeDiff, Nat.reduceEqDiff, ↓reduceIte]
      generalize spent s 2 = m
      change write (((s.writeReg64 .sp (frame s)).setMem m).setPC (site base 1))
        .x29 (frame s) =
          (((s.writeReg64 .sp (frame s)).writeReg64 .x29 (frame s)).setMem m).setPC (site base 2)
      have pc_eq : site base 1 + 4#64 = site base 2 := by
        unfold site
        rw [BitVec.add_assoc]
        rfl
      rw [write_frame_generic, pc_eq]
  · as_aux_lemma =>
      rfl


omit placement in
private theorem load_generic (s : State) (m : Memory) (pc a : Val) :
    load ((s.setMem m).setPC pc) x3 a =
      ((s.writeReg64 x3 (m.read64 a)).setMem m).setPC (pc + 4#64) := rfl

omit placement in
private theorem write_x3_generic (s : State) (m : Memory) (pc v : Val) :
    write ((s.setMem m).setPC pc) x3 v =
      ((s.writeReg64 x3 v).setMem m).setPC (pc + 4#64) := rfl

omit placement in
private theorem write_x1_generic (s : State) (m : Memory) (pc v : Val) :
    write ((s.setMem m).setPC pc) .x1 v =
      ((s.writeReg64 .x1 v).setMem m).setPC (pc + 4#64) := rfl

omit placement in
private theorem overwrite_x3 (s : State) (x y : Val) :
    (s.writeReg64 x3 x).writeReg64 x3 y = s.writeReg64 x3 y := by
  simp [State.writeReg64, RegFile.write]
  funext r
  by_cases h : r = 3#5 <;> simp [h]

omit placement in
private theorem read_written_x3 (s : State) (m : Memory) (pc v : Val) :
    (((s.writeReg64 x3 v).setMem m).setPC pc).readReg64 x3 = v := rfl

omit placement in
private theorem link_generic (s : State) (m : Memory) (fromPC nextPC link : Val) :
    ((((s.setMem m).setPC fromPC).writeReg64 .lr link).setPC nextPC) =
      ((s.writeReg64 .lr link).setMem m).setPC nextPC := rfl

omit placement in
private theorem store_generic (s : State) (m : Memory) (pc a v : Val) :
    store ((s.setMem m).setPC pc) a v =
      (s.setMem (m.write64 a v)).setPC (pc + 4#64) := rfl

omit placement in
private theorem advance_site (base : Val) (i : Nat) :
    site base i + 4#64 = site base (i + 1) := by
  simp only [site, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 600000 in
set_option linter.unusedSimpArgs false in
private theorem step2 {base : Val} {s : State} {extent : Nat} {pick : Selection extent}
    (entry : Entry base s extent pick) :
    Step base (setupState base s 2) (setupState base s 3) (site base 2,
      [(input s, 8, false)]) := by
  refine observeAt 2 (by decide) ?_ ?_ ?_ ?_ ?_ ?_
  · as_aux_lemma =>
      exact spent_loaded entry 2
  · as_aux_lemma =>
      rw [setup_status]
      exact entry.running
  · as_aux_lemma =>
      rfl
  · as_aux_lemma =>
      refine ⟨?_, fun nonsP => by contradiction⟩
      intro a n w h
      change (a,n,w) ∈ [(input s + 0#64, 8, false)] at h
      simp only [BitVec.add_zero, List.mem_singleton, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact rd entry 2
  · as_aux_lemma =>
      rw [read_input _ _ (rd entry 2)]
      simp only [setupState, Nat.reduceLeDiff, Nat.reduceEqDiff, ↓reduceIte]
      have read := spent_input s 2 entry.inputFrame
      generalize spent s 2 = m at read ⊢
      let p := (s.writeReg64 .sp (frame s)).writeReg64 .x29 (frame s)
      change load ((p.setMem m).setPC (site base 2)) x3 (input s) =
        ((p.writeReg64 x3 (s.mem.read64 (input s))).setMem m).setPC (site base 3)
      rw [load_generic, read, advance_site]
  · as_aux_lemma =>
      change (site base 2, [(input s + 0#64, 8, false)]) = _
      rw [BitVec.add_zero]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 600000 in
set_option linter.unusedSimpArgs false in
private theorem step3 {base : Val} {s : State} {extent : Nat} {pick : Selection extent}
    (entry : Entry base s extent pick) :
    Step base (setupState base s 3) (setupState base s 4) (site base 3,
      [(slot s 2, 8, true)]) := by
  refine observeAt 3 (by decide) ?_ ?_ ?_ ?_ ?_ ?_
  · as_aux_lemma =>
      exact spent_loaded entry 2
  · as_aux_lemma =>
      rw [setup_status]
      exact entry.running
  · as_aux_lemma =>
      rfl
  · as_aux_lemma =>
      refine ⟨?_, fun _ => align base s entry.alignedStack 3 (by decide)⟩
      intro a n w h
      change (a,n,w) ∈ [(frame s + 16#64, 8, true)] at h
      simp only [List.mem_singleton, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact wc entry 2 2
  · as_aux_lemma =>
      change (program base).evalInst (.str .X64 x3 (.Offset .sp 16#64)) _ = _
      have grant : (spent s 2).canWrite (frame s + 16#64) 8 = true := by simpa using wc entry 2 2
      rw [stack_store base (setupState base s 3) 16#64 (align base s entry.alignedStack 3 (by decide)) grant]
      simp only [setupState, Nat.reduceLeDiff, Nat.reduceEqDiff, ↓reduceIte]
      rw [spent3]
      generalize spent s 2 = m
      let f := (s.writeReg64 .sp (frame s)).writeReg64 .x29 (frame s)
      let p := f.writeReg64 x3 (s.mem.read64 (input s))
      change store ((p.setMem m).setPC (site base 3)) (frame s + 16#64) (s.mem.read64 (input s)) =
        (p.setMem (m.write64 (frame s + 16#64) (s.mem.read64 (input s)))).setPC (site base 4)
      rw [store_generic, advance_site]
  · as_aux_lemma =>
      rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 600000 in
set_option linter.unusedSimpArgs false in
private theorem step4 {base : Val} {s : State} {extent : Nat} {pick : Selection extent}
    (entry : Entry base s extent pick) :
    Step base (setupState base s 4) (setupState base s 5) (site base 4,
      [(node s + 1296#64, 8, false)]) := by
  refine observeAt 4 (by decide) ?_ ?_ ?_ ?_ ?_ ?_
  · as_aux_lemma =>
      exact spent_loaded entry 3
  · as_aux_lemma =>
      rw [setup_status]
      exact entry.running
  · as_aux_lemma =>
      rfl
  · as_aux_lemma =>
      refine ⟨?_, fun nonsP => by contradiction⟩
      intro a n w h
      change (a,n,w) ∈ [(node s + 1296#64, 8, false)] at h
      simp only [List.mem_singleton, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact rt entry 3
  · as_aux_lemma =>
      rw [read_table _ _ (rt entry 3)]
      simp only [setupState, Nat.reduceLeDiff, Nat.reduceEqDiff, ↓reduceIte]
      have read := table_preserved entry 3
      generalize spent s 3 = m at read ⊢
      let p := (s.writeReg64 .sp (frame s)).writeReg64 .x29 (frame s)
      change load (((p.writeReg64 x3 (s.mem.read64 (input s))).setMem m).setPC
          (site base 4)) x3 (node s + 1296#64) =
        ((p.writeReg64 x3 (s.mem.read64 (node s + 1296#64))).setMem m).setPC (site base 5)
      rw [load_generic, read, overwrite_x3, advance_site]
  · as_aux_lemma =>
      rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 600000 in
set_option linter.unusedSimpArgs false in
private theorem step5 {base : Val} {s : State} {extent : Nat} {pick : Selection extent}
    (entry : Entry base s extent pick) :
    Step base (setupState base s 5) (setupState base s 6) (site base 5,
      [(slot s 3, 8, true)]) := by
  refine observeAt 5 (by decide) ?_ ?_ ?_ ?_ ?_ ?_
  · as_aux_lemma =>
      exact spent_loaded entry 3
  · as_aux_lemma =>
      rw [setup_status]
      exact entry.running
  · as_aux_lemma =>
      rfl
  · as_aux_lemma =>
      refine ⟨?_, fun _ => align base s entry.alignedStack 5 (by decide)⟩
      intro a n w h
      change (a,n,w) ∈ [(frame s + 24#64, 8, true)] at h
      simp only [List.mem_singleton, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact wc entry 3 3
  · as_aux_lemma =>
      change (program base).evalInst (.str .X64 x3 (.Offset .sp 24#64)) _ = _
      have grant : (spent s 3).canWrite (frame s + 24#64) 8 = true := by simpa using wc entry 3 3
      rw [stack_store base (setupState base s 5) 24#64 (align base s entry.alignedStack 5 (by decide)) grant]
      simp only [setupState, Nat.reduceLeDiff, Nat.reduceEqDiff, ↓reduceIte]
      rw [spent4]
      generalize spent s 3 = m
      let f := (s.writeReg64 .sp (frame s)).writeReg64 .x29 (frame s)
      let p := f.writeReg64 x3 (s.mem.read64 (node s + 1296#64))
      change store ((p.setMem m).setPC (site base 5)) (frame s + 24#64) (s.mem.read64 (node s + 1296#64)) =
        (p.setMem (m.write64 (frame s + 24#64) (s.mem.read64 (node s + 1296#64)))).setPC (site base 6)
      rw [store_generic, advance_site]
  · as_aux_lemma =>
      rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 600000 in
set_option linter.unusedSimpArgs false in
private theorem step6 {base : Val} {s : State} {extent : Nat} {pick : Selection extent}
    (entry : Entry base s extent pick) :
    Step base (setupState base s 6) (setupState base s 7) (site base 6, []) := by
  refine observeAt 6 (by decide) ?_ ?_ ?_ ?_ ?_ ?_
  · as_aux_lemma =>
      exact spent_loaded entry 4
  · as_aux_lemma =>
      rw [setup_status]
      exact entry.running
  · as_aux_lemma =>
      rfl
  · as_aux_lemma =>
      simp [granted, observed, instructions]
  · as_aux_lemma =>
      rw [scale_lo]
      simp only [setupState, Nat.reduceLeDiff, Nat.reduceEqDiff, ↓reduceIte]
      generalize spent s 4 = m
      let p := (s.writeReg64 .sp (frame s)).writeReg64 .x29 (frame s)
      change write (((p.writeReg64 x3 (s.mem.read64 (node s + 1296#64))).setMem m).setPC
          (site base 6)) x3 0x1fb2#64 =
        ((p.writeReg64 x3 0x1fb2#64).setMem m).setPC (site base 7)
      rw [write_x3_generic, overwrite_x3, advance_site]
  · as_aux_lemma =>
      rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 600000 in
set_option linter.unusedSimpArgs false in
private theorem step7 {base : Val} {s : State} {extent : Nat} {pick : Selection extent}
    (entry : Entry base s extent pick) :
    Step base (setupState base s 7) (setupState base s 8) (site base 7, []) := by
  refine observeAt 7 (by decide) ?_ ?_ ?_ ?_ ?_ ?_
  · as_aux_lemma =>
      exact spent_loaded entry 4
  · as_aux_lemma =>
      rw [setup_status]
      exact entry.running
  · as_aux_lemma =>
      rfl
  · as_aux_lemma =>
      simp [granted, observed, instructions]
  · as_aux_lemma =>
      rw [scale_mid]
      simp only [setupState, Nat.reduceLeDiff, Nat.reduceEqDiff, ↓reduceIte]
      generalize spent s 4 = m
      let p := (s.writeReg64 .sp (frame s)).writeReg64 .x29 (frame s)
      let t := ((p.writeReg64 x3 0x1fb2#64).setMem m).setPC (site base 7)
      change write t x3 ((t.readReg64 x3 &&& 0xffffffff0000ffff#64) ||| 0xb1fb0000#64) =
        ((p.writeReg64 x3 0xb1fb1fb2#64).setMem m).setPC (site base 8)
      have word : t.readReg64 x3 = 0x1fb2#64 := read_written_x3 _ _ _ _
      rw [word]
      change write (((p.writeReg64 x3 0x1fb2#64).setMem m).setPC
          (site base 7)) x3 0xb1fb1fb2#64 = _
      rw [write_x3_generic, overwrite_x3, advance_site]
  · as_aux_lemma =>
      rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 600000 in
set_option linter.unusedSimpArgs false in
private theorem step8 {base : Val} {s : State} {extent : Nat} {pick : Selection extent}
    (entry : Entry base s extent pick) :
    Step base (setupState base s 8) (setupState base s 9) (site base 8, []) := by
  refine observeAt 8 (by decide) ?_ ?_ ?_ ?_ ?_ ?_
  · as_aux_lemma =>
      exact spent_loaded entry 4
  · as_aux_lemma =>
      rw [setup_status]
      exact entry.running
  · as_aux_lemma =>
      rfl
  · as_aux_lemma =>
      simp [granted, observed, instructions]
  · as_aux_lemma =>
      rw [scale_hi]
      simp only [setupState, Nat.reduceLeDiff, Nat.reduceEqDiff, ↓reduceIte]
      generalize spent s 4 = m
      let p := (s.writeReg64 .sp (frame s)).writeReg64 .x29 (frame s)
      let t := ((p.writeReg64 x3 0xb1fb1fb2#64).setMem m).setPC (site base 8)
      change write t x3 ((t.readReg64 x3 &&& 0xffff0000ffffffff#64) ||| 0x100000000#64) =
        ((p.writeReg64 x3 0x1b1fb1fb2#64).setMem m).setPC (site base 9)
      have word : t.readReg64 x3 = 0xb1fb1fb2#64 := read_written_x3 _ _ _ _
      rw [word]
      change write (((p.writeReg64 x3 0xb1fb1fb2#64).setMem m).setPC
          (site base 8)) x3 0x1b1fb1fb2#64 = _
      rw [write_x3_generic, overwrite_x3, advance_site]
  · as_aux_lemma =>
      rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 600000 in
set_option linter.unusedSimpArgs false in
private theorem step9 {base : Val} {s : State} {extent : Nat} {pick : Selection extent}
    (entry : Entry base s extent pick) :
    Step base (setupState base s 9) (setupState base s 10) (site base 9,
      [(slot s 4, 8, true)]) := by
  refine observeAt 9 (by decide) ?_ ?_ ?_ ?_ ?_ ?_
  · as_aux_lemma =>
      exact spent_loaded entry 4
  · as_aux_lemma =>
      rw [setup_status]
      exact entry.running
  · as_aux_lemma =>
      rfl
  · as_aux_lemma =>
      refine ⟨?_, fun _ => align base s entry.alignedStack 9 (by decide)⟩
      intro a n w h
      change (a,n,w) ∈ [(frame s + 32#64, 8, true)] at h
      simp only [List.mem_singleton, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact wc entry 4 4
  · as_aux_lemma =>
      change (program base).evalInst (.str .X64 x3 (.Offset .sp 32#64)) _ = _
      have grant : (spent s 4).canWrite (frame s + 32#64) 8 = true := by simpa using wc entry 4 4
      rw [stack_store base (setupState base s 9) 32#64 (align base s entry.alignedStack 9 (by decide)) grant]
      simp only [setupState, Nat.reduceLeDiff, Nat.reduceEqDiff, ↓reduceIte]
      rw [spent5]
      generalize spent s 4 = m
      let f := (s.writeReg64 .sp (frame s)).writeReg64 .x29 (frame s)
      let p := f.writeReg64 x3 (0x1b1fb1fb2#64)
      change store ((p.setMem m).setPC (site base 9)) (frame s + 32#64) (0x1b1fb1fb2#64) =
        (p.setMem (m.write64 (frame s + 32#64) (0x1b1fb1fb2#64))).setPC (site base 10)
      rw [store_generic, advance_site]
  · as_aux_lemma =>
      rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 600000 in
set_option linter.unusedSimpArgs false in
private theorem step10 {base : Val} {s : State} {extent : Nat} {pick : Selection extent}
    (entry : Entry base s extent pick) :
    Step base (setupState base s 10) (setupState base s 11) (site base 10, []) := by
  refine observeAt 10 (by decide) ?_ ?_ ?_ ?_ ?_ ?_
  · as_aux_lemma =>
      exact spent_loaded entry 5
  · as_aux_lemma =>
      rw [setup_status]
      exact entry.running
  · as_aux_lemma =>
      rfl
  · as_aux_lemma =>
      simp [granted, observed, instructions]
  · as_aux_lemma =>
      rw [descriptor]
      simp only [setupState, Nat.reduceLeDiff, Nat.reduceEqDiff, ↓reduceIte]
      generalize spent s 5 = m
      let f := (s.writeReg64 .sp (frame s)).writeReg64 .x29 (frame s)
      let p := f.writeReg64 x3 0x1b1fb1fb2#64
      change write ((p.setMem m).setPC (site base 10)) .x1 (frame s + 16#64) =
        ((p.writeReg64 .x1 (frame s + 16#64)).setMem m).setPC (site base 11)
      rw [write_x1_generic, advance_site]
  · as_aux_lemma =>
      rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 600000 in
set_option linter.unusedSimpArgs false in
private theorem step11 {base : Val} {s : State} {extent : Nat} {pick : Selection extent}
    (entry : Entry base s extent pick) :
    Step base (setupState base s 11) (setupState base s 12) (site base 11, []) := by
  refine observeAt 11 (by decide) ?_ ?_ ?_ ?_ ?_ ?_
  · as_aux_lemma =>
      exact spent_loaded entry 5
  · as_aux_lemma =>
      rw [setup_status]
      exact entry.running
  · as_aux_lemma =>
      rfl
  · as_aux_lemma =>
      simp [granted, observed, instructions]
  · as_aux_lemma =>
      rw [branch_leaf _ _ rfl]
      simp only [setupState, Nat.reduceLeDiff, Nat.reduceEqDiff, ↓reduceIte]
      generalize spent s 5 = m
      rw [link_generic]
  · as_aux_lemma =>
      rfl

set_option maxRecDepth 12000 in
theorem setup_steps {base : Val} {s : State} {extent : Nat} {pick : Selection extent}
    (entry : Entry base s extent pick) :
    Retires base (setupTrace base s) s (setupState base s 12) :=
  .next (step0 entry) <| .next (step1 entry) <| .next (step2 entry) <| .next (step3 entry) <|
  .next (step4 entry) <| .next (step5 entry) <| .next (step6 entry) <| .next (step7 entry) <|
  .next (step8 entry) <| .next (step9 entry) <| .next (step10 entry) <| .next (step11 entry) <| .done _

end Libp2p.ConnHandle.ARM64
