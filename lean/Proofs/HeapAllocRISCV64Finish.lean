import Proofs.HeapAllocRISCV64Frame
noncomputable section
namespace Libp2p.HeapAlloc.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 5500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


variable {k j pos : Nat}

theorem runFinish (e : Boundary c p s) (block : Block c.q k pos)
    (h : Splitting c p s t k k pos) :
    ∃ u, Segment c.base c.caller t (record c (.finish k pos)) u ∧ Done c p s u ∧
      u.mem = (applyEdits (storeWord p) c.state c.output t (edits c.q (.finish k pos))).mem := by
  let t0 := t
  have l0 := h.live
  obtain ⟨sa,_,_,off⟩ := blockSlots e.valid block
  have w1 := Before.store e h.before sa (by omega) (word k)
  have su := usageSlot e.valid
  have w2 := Delta.word e w1.intact (writeSlot su) (wordOwned e (writeSlot su)) (word (c.q.used+2^k))
  have ex32 := branch32 e l0 h.width h.req
  have test32 : ((word (2^k)) = (word (2^k))) := rfl
  dsimp only at ex32
  erw [if_pos test32] at ex32
  let t1 := redirect c.base 32 46 t0
  obtain ⟨h32,l1⟩ := l0.taken (j:=46) e ex32
  have edge32 : Recorded c (event c.base 32) t0 t1 := h32.recorded rfl
  have at1_5 : t1.regs.get? .x5 = some (c.state+word (c.q.start+pos)) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact h.blk
  have eq46 : (c.state+word (c.q.start+pos)) + 0#64 = c.state+word (c.q.start+pos) := by rw [BitVec.add_zero]
  have at1_13 : t1.regs.get? .x13 = some (word k) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact h.ord
  let t2 := storeAdvanced p c.base 46 t1 (c.state+word (c.q.start+pos)) (word k)
  obtain ⟨h46,l2⟩ := l1.store (j:=47) (ptr:=(c.state+word (c.q.start+pos))) (a:=c.state+word (c.q.start+pos)) (word:=(word k))
    e (.Regidx 13) (.Regidx 5) 0 rfl (writeSlot (sa)) (aligned_offset _ (c.q.start+pos) e.stateAligned (sa).1) eq46
    (reg5 _ _ ((prepare_read (by decide)).trans at1_5)) (reg13 _ _ ((prepare_read (by decide)).trans at1_13)) rfl
  have edge46 : Recorded c (event c.base 46 (some (c.state+word (c.q.start+pos),8))) t1 t2 := by
    apply h46.recorded
    change event c.base 46 ((t1.regs.get? .x5).map (fun x => (x + 0#64,8))) = _
    rw [at1_5,Option.map_some,eq46]
  have at2_10 : t2.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t2,t1,advance_other,proceeded,redirected,store_other]
    exact h.state
  have eq47 : (c.state) + 1976#64 = c.state+word (1976) := by rfl
  have read47 : loadWord p t2 (c.state+word (1976)) = word c.q.used := by
    rw [sameRead p (show t2.mem = (storeWord p t (c.state+word (c.q.start+pos)) (word k)).mem from rfl)]
    exact w1.used
  let t3 := advanceRegister c.base 47 t2 .x6 (word c.q.used)
  obtain ⟨h47,l3⟩ := l2.load (j:=48) (ptr:=(c.state)) (a:=c.state+word (1976)) (word:=word c.q.used) e
    (.Regidx 10) (.Regidx 6) 1976 .x6 id rfl (readSlot (su)) (aligned_offset _ (1976) e.stateAligned (su).1) eq47
    (reg10 _ _ ((prepare_read (by decide)).trans at2_10)) read47 put6 rfl (by decide) rfl
  have edge47 : Recorded c (event c.base 47 (some (c.state+word (1976),8))) t2 t3 := by
    apply h47.recorded
    change event c.base 47 ((t2.regs.get? .x10).map (fun x => (x + 1976#64,8))) = _
    rw [at2_10,Option.map_some,eq47]
  have at3_6 : t3.regs.get? .x6 = some (word c.q.used) := advance_known _ _ _ _ _ (by decide)
  have at3_14 : t3.regs.get? .x14 = some (word (2^k)) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact h.width
  have ex48 := Observed.RISCV64.execute_add (prepared c.base 48 t3) _ (.Regidx 14) (.Regidx 6) (.Regidx 6)
    (word c.q.used) (word (2^k)) (reg6 _ _ ((prepare_read (by decide)).trans at3_6)) (reg14 _ _ ((prepare_read (by decide)).trans at3_14)) (put6 _ _)
  have value48 : (word c.q.used) + (word (2^k)) = word (c.q.used+2^k) := (BitVec.ofNat_add ..).symm
  erw [value48] at ex48
  let t4 := advanceRegister c.base 48 t3 .x6 (word (c.q.used+2^k))
  obtain ⟨h48,l4⟩ := l3.writeReg (j:=49) e .x6 (word (c.q.used+2^k)) rfl (by decide) rfl ex48
  have edge48 : Recorded c (event c.base 48) t3 t4 := h48.recorded rfl
  have at4_6 : t4.regs.get? .x6 = some (word (c.q.used+2^k)) := advance_known _ _ _ _ _ (by decide)
  have at4_10 : t4.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t4,t3,advance_other,proceeded,redirected,store_other]
    exact at2_10
  have eq49 : (c.state) + 1976#64 = c.state+word (1976) := by rfl
  let t5 := storeAdvanced p c.base 49 t4 (c.state+word (1976)) (word (c.q.used+2^k))
  obtain ⟨h49,l5⟩ := l4.store (j:=50) (ptr:=(c.state)) (a:=c.state+word (1976)) (word:=(word (c.q.used+2^k)))
    e (.Regidx 6) (.Regidx 10) 1976 rfl (writeSlot (su)) (aligned_offset _ (1976) e.stateAligned (su).1) eq49
    (reg10 _ _ ((prepare_read (by decide)).trans at4_10)) (reg6 _ _ ((prepare_read (by decide)).trans at4_6)) rfl
  have edge49 : Recorded c (event c.base 49 (some (c.state+word (1976),8))) t4 t5 := by
    apply h49.recorded
    change event c.base 49 ((t4.regs.get? .x10).map (fun x => (x + 1976#64,8))) = _
    rw [at4_10,Option.map_some,eq49]
  rw [edits]
  simp only [applyEdits,List.foldl_cons,List.foldl_nil,List.cons_append,List.nil_append,List.append_nil,Option.elim,link,HeapFree.link,usage,HeapFree.usage,payload]
  obtain ⟨u,tail,st,pc,status,m⟩ := success50 e (m:=(storeWord p (storeWord p t (c.state+word (c.q.start+pos)) (word k)) (c.state+word (1976)) (word (c.q.used+2^k)))) l5 rfl
  exact ⟨u,edge32 (edge46 (edge47 (edge48 (edge49 (tail))))),⟨st,pc,status,w2.same (u:=u) m⟩,m⟩

end Libp2p.HeapAlloc.RISCV64
