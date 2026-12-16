import Proofs.GSPushRISCV64Gates
noncomputable section
namespace Libp2p.GSPush.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 reg31 put31 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}




theorem release (e : Boundary c p s) (h : Probe c p s t 38) :
    ∃ u, Segment c.base c.caller t (releasePhase c) u ∧ Staged c p s u := by
  obtain ⟨l38,st,arg,sp,mem⟩ := h
  let m39 := storeAdvanced p c.base 38 t c.slot 0
  obtain ⟨h38,l39⟩ := l38.store (j:=39) (ptr:=c.input) (a:=c.slot) (word:=0) e
    (.Regidx 0) (.Regidx 11) 8 rfl (.inr (.inl rfl)) (slot_aligned e) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans arg)) rfl rfl
  have r38 : Recorded c (event c.base 38 (some (c.input+8,8))) t m39 := by
    apply h38.recorded
    change event c.base 38 ((t.regs.get? .x11).map (fun x => (x + 8#64,8))) = _
    rw [arg]; rfl
  obtain ⟨h39,stable⟩ := transfer e l39
  have r39 : Recorded c (event c.base 39) m39 (enterLeaf c.base m39) := h39.recorded rfl
  refine ⟨_,r38 (r39 (.done _)),stable,?_,read_put _ _ _,?_,?_,?_,?_⟩
  · exact storeEq (a:=c.slot) (v:=0) p mem
  · rw [enterLeaf,read_put_other _ _ _ _ (by decide),read_put,linkAddress]; rfl
  all_goals simp (disch := decide) only [m39,enter_other,store_other,st,arg,sp,Call.leaf]
theorem resume (no : ¬accept c.q) (e : Boundary c p s) (h : Staged c p s t)
    (st : HeapFree.RISCV64.Stable p t u)
    (pc : u.regs.get? .PC = some c.leaf.caller)
    (mem : u.mem = (HeapFree.RISCV64.result c.leaf p t).mem) :
    Live c p s u 40 ∧ loadWord p u c.frame = c.caller ∧
    u.mem = (result c p s).mem ∧ Footprint c p s u := by
  have foot := HeapFree.RISCV64.footprint (boundary e h) mem
  have all : Footprint c p s u := by
    intro a out
    rw [foot a (fun _ x => out _ (.inl x)),h.mem]
    exact outside e _ out
  refine ⟨⟨h.stable.callee st,?_,pc⟩,?_,?_,all⟩
  · intro i hi
    have fit : image.length ≤ executableExtent := by decide +kernel
    have text := region_contains_offset _ e.textValid i (Nat.lt_of_lt_of_le hi fit)
    have same := all (p.physical (c.base+word i)) (fun _ z => e.apart _ z _ (.inl text))
    change (u.mem[(p.physical (c.base+word i)).toNat]?).getD 0 = _
    rw [same]
    exact e.image i hi
  · refine Eq.trans ?_ (savedLink e)
    unfold loadWord
    apply mapped_equal
    intro i hi
    have away (x : Address) (hx : c.leaf.owned x) :
        p.physical (address c.frame i) ≠ p.physical x := by
      intro eq
      have same := e.injective _ _ (.inr (.inl (frameByte e hi))) (.inl hx) eq
      exact e.disjoint _ hx (same ▸ frameByte e hi)
    change (u.mem[(p.physical (address c.frame i)).toNat]?).getD 0 =
      ((saved c p s).mem[(p.physical (address c.frame i)).toNat]?).getD 0
    rw [foot _ away,h.mem]
  · rw [mem,result,reference,if_neg no]
    have hmem := h.mem
    dsimp only [saved,Call.slot] at hmem
    have same := HeapFree.RISCV64.sameWrites p c.state hmem (HeapFree.reference c.q.heap)
    dsimp only [HeapFree.RISCV64.result,Call.leaf,HeapFree.expected,id]
    exact same
end Libp2p.GSPush.RISCV64
