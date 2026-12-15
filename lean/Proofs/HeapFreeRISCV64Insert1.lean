import Proofs.HeapFreeRISCV64Loop
import Proofs.ObservedRISCV64
noncomputable section
namespace Libp2p.HeapFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



theorem checkInsert1 (e : Boundary c p s) (l43 : Live c p s t 43)
    {k : Block} (h : Loop c k t) (l : Layout c.q (.stop k))
    (old : loadWord p t (c.state+word (head k.order)) = link (c.q.first k.order))
    (tag : t.regs.get? .x29 = some (freeTag k.order))
    {y : Nat} (hn : c.q.first k.order = some y) :
    ∃ u, Segment c.base c.caller t (attach c k) u ∧ Live c p s u 52 ∧
      u.mem = (applyEdits (storeWord p) c.state t (insert c.q k)).mem := by
  have v := e.valid
  have hdr := l.1.2.2.2.2
  have s0 := slotTag v hdr
  have s1 := slotBlock v hdr 8 (by decide) (by decide)
  have s2 := slotBlock v hdr 16 (by decide) (by decide)
  have sh := slotHead v l.1
  simp only [hn,link,Option.elim_none,Option.elim_some] at old

  have f := inside (l.2.2 _ hn).1
  have nn := notNil v f
  have s4 := slotBlock v f 16 (by decide) (by decide)
  let t44 := advanceRegister c.base 43 t .x6 (c.state+word (c.q.start+k.pos))
  have ex43 := Observed.RISCV64.execute_add (prepared c.base 43 t) _ (.Regidx 13) (.Regidx 12) (.Regidx 6) (c.state+word c.q.start) (word k.pos)
    (reg12 _ _ ((prepare_read (by decide)).trans h.heap)) (reg13 _ _ ((prepare_read (by decide)).trans h.pos)) (put6 _ _)
  have val43 : (c.state+word c.q.start) + (word k.pos) = c.state+word (c.q.start+k.pos) := plus _ _ _
  rw [val43] at ex43
  obtain ⟨h43,l44⟩ := l43.writeReg (j := 44) e .x6 (c.state+word (c.q.start+k.pos)) rfl (by decide) rfl ex43
  have edge43 : Recorded c (event c.base 43) t t44 := h43.recorded rfl
  have r44_6 : t44.regs.get? .x6 = some (c.state+word (c.q.start+k.pos)) := advance_known _ _ _ _ _ (by decide)
  have r44_12 : t44.regs.get? .x12 = some (c.state+word c.q.start) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans h.heap
  have r44_13 : t44.regs.get? .x13 = some (word k.pos) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans h.pos
  have r44_17 : t44.regs.get? .x17 = some (c.state+word (head k.order)) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans h.list
  have r44_29 : t44.regs.get? .x29 = some (freeTag k.order) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans tag
  have r44_30 : t44.regs.get? .x30 = some (nilLink) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans h.nil
  have addr44 : (c.state+word (head k.order)) + sign_extend (m := 64) (0#12) = c.state+word (head k.order) := (BitVec.add_zero _)
  let t45 := advanceRegister c.base 44 t44 .x7 (word y)
  obtain ⟨h44,l45⟩ := l44.load (j := 45) (word := word y) (ptr := c.state+word (head k.order)) (a := c.state+word (head k.order)) e
    (.Regidx 17) (.Regidx 7) 0 .x7 (fun w => w) rfl ⟨rfl,Or.inr ⟨_, sh,rfl⟩⟩
    (aligned_offset _ _ e.stateAligned sh.1) addr44 (reg17 _ _ ((prepare_read (by decide)).trans r44_17))
    (old) put7 rfl (by decide) rfl
  have edge44 : Recorded c (event c.base 44 (some (c.state+word (head k.order),8))) t44 t45 := by
    apply h44.recorded
    change event c.base 44 ((t44.regs.get? .x17).map (fun x => (x + sign_extend (m := 64) (0#12),8))) = _
    rw [r44_17]
    simp only [Option.map_some,addr44]
  have r45_6 : t45.regs.get? .x6 = some (c.state+word (c.q.start+k.pos)) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r44_6
  have r45_7 : t45.regs.get? .x7 = some (word y) := advance_known _ _ _ _ _ (by decide)
  have r45_12 : t45.regs.get? .x12 = some (c.state+word c.q.start) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r44_12
  have r45_13 : t45.regs.get? .x13 = some (word k.pos) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r44_13
  have r45_17 : t45.regs.get? .x17 = some (c.state+word (head k.order)) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r44_17
  have r45_29 : t45.regs.get? .x29 = some (freeTag k.order) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r44_29
  have r45_30 : t45.regs.get? .x30 = some (nilLink) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r44_30
  have addr45 : (c.state+word (c.q.start+k.pos)) + sign_extend (m := 64) (0#12) = c.state+word (c.q.start+k.pos) := (BitVec.add_zero _)
  let t46 := storeAdvanced p c.base 45 t45 (c.state+word (c.q.start+k.pos)) (freeTag k.order)
  obtain ⟨h45,l46⟩ := l45.store (j := 46) (word := freeTag k.order) (ptr := c.state+word (c.q.start+k.pos)) (a := c.state+word (c.q.start+k.pos)) e
    (.Regidx 29) (.Regidx 6) 0 rfl ⟨_, s0,rfl⟩
    (aligned_offset _ _ e.stateAligned s0.1) addr45 (reg6 _ _ ((prepare_read (by decide)).trans r45_6)) (reg29 _ _ ((prepare_read (by decide)).trans r45_29)) rfl
  have edge45 : Recorded c (event c.base 45 (some (c.state+word (c.q.start+k.pos),8))) t45 t46 := by
    apply h45.recorded
    change event c.base 45 ((t45.regs.get? .x6).map (fun x => (x + sign_extend (m := 64) (0#12),8))) = _
    rw [r45_6]
    simp only [Option.map_some,addr45]
  have r46_6 : t46.regs.get? .x6 = some (c.state+word (c.q.start+k.pos)) := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans r45_6
  have r46_7 : t46.regs.get? .x7 = some (word y) := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans r45_7
  have r46_12 : t46.regs.get? .x12 = some (c.state+word c.q.start) := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans r45_12
  have r46_13 : t46.regs.get? .x13 = some (word k.pos) := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans r45_13
  have r46_17 : t46.regs.get? .x17 = some (c.state+word (head k.order)) := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans r45_17
  have r46_30 : t46.regs.get? .x30 = some (nilLink) := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans r45_30
  have addr46 : (c.state+word (c.q.start+k.pos)) + sign_extend (m := 64) (8#12) = c.state+word (c.q.start+k.pos+8) := (plus c.state _ 8)
  let t47 := storeAdvanced p c.base 46 t46 (c.state+word (c.q.start+k.pos+8)) (word y)
  obtain ⟨h46,l47⟩ := l46.store (j := 47) (word := word y) (ptr := c.state+word (c.q.start+k.pos)) (a := c.state+word (c.q.start+k.pos+8)) e
    (.Regidx 7) (.Regidx 6) 8 rfl ⟨_, s1,rfl⟩
    (aligned_offset _ _ e.stateAligned s1.1) addr46 (reg6 _ _ ((prepare_read (by decide)).trans r46_6)) (reg7 _ _ ((prepare_read (by decide)).trans r46_7)) rfl
  have edge46 : Recorded c (event c.base 46 (some (c.state+word (c.q.start+k.pos+8),8))) t46 t47 := by
    apply h46.recorded
    change event c.base 46 ((t46.regs.get? .x6).map (fun x => (x + sign_extend (m := 64) (8#12),8))) = _
    rw [r46_6]
    simp only [Option.map_some,addr46]
  have r47_6 : t47.regs.get? .x6 = some (c.state+word (c.q.start+k.pos)) := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans r46_6
  have r47_7 : t47.regs.get? .x7 = some (word y) := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans r46_7
  have r47_12 : t47.regs.get? .x12 = some (c.state+word c.q.start) := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans r46_12
  have r47_13 : t47.regs.get? .x13 = some (word k.pos) := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans r46_13
  have r47_17 : t47.regs.get? .x17 = some (c.state+word (head k.order)) := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans r46_17
  have r47_30 : t47.regs.get? .x30 = some (nilLink) := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans r46_30
  have addr47 : (c.state+word (c.q.start+k.pos)) + sign_extend (m := 64) (16#12) = c.state+word (c.q.start+k.pos+16) := (plus c.state _ 16)
  let t48 := storeAdvanced p c.base 47 t47 (c.state+word (c.q.start+k.pos+16)) (nilLink)
  obtain ⟨h47,l48⟩ := l47.store (j := 48) (word := nilLink) (ptr := c.state+word (c.q.start+k.pos)) (a := c.state+word (c.q.start+k.pos+16)) e
    (.Regidx 30) (.Regidx 6) 16 rfl ⟨_, s2,rfl⟩
    (aligned_offset _ _ e.stateAligned s2.1) addr47 (reg6 _ _ ((prepare_read (by decide)).trans r47_6)) (reg30 _ _ ((prepare_read (by decide)).trans r47_30)) rfl
  have edge47 : Recorded c (event c.base 47 (some (c.state+word (c.q.start+k.pos+16),8))) t47 t48 := by
    apply h47.recorded
    change event c.base 47 ((t47.regs.get? .x6).map (fun x => (x + sign_extend (m := 64) (16#12),8))) = _
    rw [r47_6]
    simp only [Option.map_some,addr47]
  have r48_7 : t48.regs.get? .x7 = some (word y) := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans r47_7
  have r48_12 : t48.regs.get? .x12 = some (c.state+word c.q.start) := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans r47_12
  have r48_13 : t48.regs.get? .x13 = some (word k.pos) := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans r47_13
  have r48_17 : t48.regs.get? .x17 = some (c.state+word (head k.order)) := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans r47_17
  have r48_30 : t48.regs.get? .x30 = some (nilLink) := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans r47_30
  have ex48 := branch48 e l48 r48_7 r48_30
  simp only [if_neg (nn)] at ex48
  let t49 := proceed c.base 48 t48
  obtain ⟨h48,l49⟩ := l48.fall (j := 49) e rfl ex48
  have edge48 : Recorded c (event c.base 48) t48 t49 := h48.recorded rfl
  have r49_7 : t49.regs.get? .x7 = some (word y) := (proceeded _ _ _ _ (by decide) (by decide)).trans r48_7
  have r49_12 : t49.regs.get? .x12 = some (c.state+word c.q.start) := (proceeded _ _ _ _ (by decide) (by decide)).trans r48_12
  have r49_13 : t49.regs.get? .x13 = some (word k.pos) := (proceeded _ _ _ _ (by decide) (by decide)).trans r48_13
  have r49_17 : t49.regs.get? .x17 = some (c.state+word (head k.order)) := (proceeded _ _ _ _ (by decide) (by decide)).trans r48_17
  let t50 := advanceRegister c.base 49 t49 .x6 (c.state+word (c.q.start+y))
  have ex49 := Observed.RISCV64.execute_add (prepared c.base 49 t49) _ (.Regidx 7) (.Regidx 12) (.Regidx 6) (c.state+word c.q.start) (word y)
    (reg12 _ _ ((prepare_read (by decide)).trans r49_12)) (reg7 _ _ ((prepare_read (by decide)).trans r49_7)) (put6 _ _)
  have val49 : (c.state+word c.q.start) + (word y) = c.state+word (c.q.start+y) := plus _ _ _
  rw [val49] at ex49
  obtain ⟨h49,l50⟩ := l49.writeReg (j := 50) e .x6 (c.state+word (c.q.start+y)) rfl (by decide) rfl ex49
  have edge49 : Recorded c (event c.base 49) t49 t50 := h49.recorded rfl
  have r50_6 : t50.regs.get? .x6 = some (c.state+word (c.q.start+y)) := advance_known _ _ _ _ _ (by decide)
  have r50_13 : t50.regs.get? .x13 = some (word k.pos) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r49_13
  have r50_17 : t50.regs.get? .x17 = some (c.state+word (head k.order)) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r49_17
  have addr50 : (c.state+word (c.q.start+y)) + sign_extend (m := 64) (16#12) = c.state+word (c.q.start+y+16) := (plus c.state _ 16)
  let t51 := storeAdvanced p c.base 50 t50 (c.state+word (c.q.start+y+16)) (word k.pos)
  obtain ⟨h50,l51⟩ := l50.store (j := 51) (word := word k.pos) (ptr := c.state+word (c.q.start+y)) (a := c.state+word (c.q.start+y+16)) e
    (.Regidx 13) (.Regidx 6) 16 rfl ⟨_, s4,rfl⟩
    (aligned_offset _ _ e.stateAligned s4.1) addr50 (reg6 _ _ ((prepare_read (by decide)).trans r50_6)) (reg13 _ _ ((prepare_read (by decide)).trans r50_13)) rfl
  have edge50 : Recorded c (event c.base 50 (some (c.state+word (c.q.start+y+16),8))) t50 t51 := by
    apply h50.recorded
    change event c.base 50 ((t50.regs.get? .x6).map (fun x => (x + sign_extend (m := 64) (16#12),8))) = _
    rw [r50_6]
    simp only [Option.map_some,addr50]
  have r51_13 : t51.regs.get? .x13 = some (word k.pos) := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans r50_13
  have r51_17 : t51.regs.get? .x17 = some (c.state+word (head k.order)) := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans r50_17
  have addr51 : (c.state+word (head k.order)) + sign_extend (m := 64) (0#12) = c.state+word (head k.order) := (BitVec.add_zero _)
  let t52 := storeAdvanced p c.base 51 t51 (c.state+word (head k.order)) (word k.pos)
  obtain ⟨h51,l52⟩ := l51.store (j := 52) (word := word k.pos) (ptr := c.state+word (head k.order)) (a := c.state+word (head k.order)) e
    (.Regidx 13) (.Regidx 17) 0 rfl ⟨_, sh,rfl⟩
    (aligned_offset _ _ e.stateAligned sh.1) addr51 (reg17 _ _ ((prepare_read (by decide)).trans r51_17)) (reg13 _ _ ((prepare_read (by decide)).trans r51_13)) rfl
  have edge51 : Recorded c (event c.base 51 (some (c.state+word (head k.order),8))) t51 t52 := by
    apply h51.recorded
    change event c.base 51 ((t51.regs.get? .x17).map (fun x => (x + sign_extend (m := 64) (0#12),8))) = _
    rw [r51_17]
    simp only [Option.map_some,addr51]
  refine ⟨t52,?_,l52,?_⟩
  · rw [attach,hn]
    exact edge43 (edge44 (edge45 (edge46 (edge47 (edge48 (edge49 (edge50 (edge51 (.done _)))))))))
  rw [insert,hn]
  rfl

end Libp2p.HeapFree.RISCV64
