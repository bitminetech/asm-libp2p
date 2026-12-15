import Proofs.GSAllocRISCV64Frame
noncomputable section
namespace Libp2p.GSAlloc.RISCV64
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



theorem runInit (e : Boundary c p s) {k j pos : Nat}
    (block : Block c.q k pos) (h : Selected c p s t j k pos) :
    ∃ u, Segment c.base c.caller t (record c (.init pos)) u ∧ Splitting c p s u j k pos ∧
      u.mem = (applyEdits (storeWord p) c.state c.output t (edits c.q (.init pos))).mem := by
  obtain ⟨sa,sb,sc,off⟩ := chunkSlots e.valid block
  have w1 := Before.store e h.before sa (by omega) nilLink
  have w2 := Before.store e w1 sb (by omega) (word c.q.bytes)
  have w3 := Before.store e w2 sc (by omega) 0
  have rd : loadWord p t c.input = word c.q.bytes := by
    refine Eq.trans ?_ e.fields.request
    apply mapped_equal
    exact fun i hi => Delta.outside e h.before.intact (fun _ h => h) (.inr (.inl ⟨i,hi,rfl⟩))
  let t1 := advanceRegister c.base 33 t .x6 (word c.q.bytes)
  obtain ⟨h0,l1⟩ := h.live.load (j:=34) (ptr:=c.output) (a:=c.input) (word:=word c.q.bytes) e
    (.Regidx 12) (.Regidx 6) 8 .x6 id rfl ⟨rfl,.inl rfl⟩ e.inputAligned rfl
    (reg12 _ _ ((prepare_read (by decide)).trans h.dst)) rd put6 rfl (by decide) rfl
  have edge0 : Recorded c (event c.base 33 (some (c.input,8))) t t1 := by
    apply h0.recorded
    change event c.base 33 ((t.regs.get? .x12).map (fun x => (x + 8#64,8))) = _
    rw [h.dst]; rfl
  have val1 : t1.regs.get? .x6 = some (word c.q.bytes) := advance_known _ _ _ _ _ (by decide)
  have ptr1 : t1.regs.get? .x5 = some (c.state+word (c.q.start+pos)) := by
    simp (disch := decide) only [t1,advance_other,store_other]
    exact h.blk
  have src1 : t1.regs.get? .x7 = some (nilLink) := by
    simp (disch := decide) only [t1,advance_other,store_other]
    exact h.nil
  have eq1 : c.state+word (c.q.start+pos)+16#64 = c.state+word (c.q.start+pos+16) := by
    simp only [word,BitVec.ofNat_add,BitVec.add_assoc]
  let t2 := storeAdvanced p c.base 34 t1 (c.state+word (c.q.start+pos+16)) (nilLink)
  obtain ⟨h1,l2⟩ := l1.store (j:=35) (ptr:=c.state+word (c.q.start+pos)) (a:=c.state+word (c.q.start+pos+16)) (word:=nilLink)
    e (.Regidx 7) (.Regidx 5) 16 rfl (writeSlot sa) (aligned_offset _ _ e.stateAligned sa.1) eq1
    (reg5 _ _ ((prepare_read (by decide)).trans ptr1)) (reg7 _ _ ((prepare_read (by decide)).trans src1)) rfl
  have edge1 : Recorded c (event c.base 34 (some (c.state+word (c.q.start+pos+16),8))) t1 t2 := by
    apply h1.recorded
    change event c.base 34 ((t1.regs.get? .x5).map (fun x => (x + 16#64,8))) = _
    rw [ptr1,Option.map_some,eq1]
  have ptr2 : t2.regs.get? .x5 = some (c.state+word (c.q.start+pos)) := by
    simp (disch := decide) only [t2,t1,advance_other,store_other]
    exact h.blk
  have src2 : t2.regs.get? .x6 = some (word c.q.bytes) := by
    simp (disch := decide) only [t2,advance_other,store_other]
    exact val1
  have eq2 : c.state+word (c.q.start+pos)+24#64 = c.state+word (c.q.start+pos+24) := by
    simp only [word,BitVec.ofNat_add,BitVec.add_assoc]
  let t3 := storeAdvanced p c.base 35 t2 (c.state+word (c.q.start+pos+24)) (word c.q.bytes)
  obtain ⟨h2,l3⟩ := l2.store (j:=36) (ptr:=c.state+word (c.q.start+pos)) (a:=c.state+word (c.q.start+pos+24)) (word:=word c.q.bytes)
    e (.Regidx 6) (.Regidx 5) 24 rfl (writeSlot sb) (aligned_offset _ _ e.stateAligned sb.1) eq2
    (reg5 _ _ ((prepare_read (by decide)).trans ptr2)) (reg6 _ _ ((prepare_read (by decide)).trans src2)) rfl
  have edge2 : Recorded c (event c.base 35 (some (c.state+word (c.q.start+pos+24),8))) t2 t3 := by
    apply h2.recorded
    change event c.base 35 ((t2.regs.get? .x5).map (fun x => (x + 24#64,8))) = _
    rw [ptr2,Option.map_some,eq2]
  have ptr3 : t3.regs.get? .x5 = some (c.state+word (c.q.start+pos)) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,store_other]
    exact h.blk
  have eq3 : c.state+word (c.q.start+pos)+32#64 = c.state+word (c.q.start+pos+32) := by
    simp only [word,BitVec.ofNat_add,BitVec.add_assoc]
  let t4 := storeAdvanced p c.base 36 t3 (c.state+word (c.q.start+pos+32)) (0)
  obtain ⟨h3,l4⟩ := l3.store (j:=37) (ptr:=c.state+word (c.q.start+pos)) (a:=c.state+word (c.q.start+pos+32)) (word:=0)
    e (.Regidx 0) (.Regidx 5) 32 rfl (writeSlot sc) (aligned_offset _ _ e.stateAligned sc.1) eq3
    (reg5 _ _ ((prepare_read (by decide)).trans ptr3)) rfl rfl
  have edge3 : Recorded c (event c.base 36 (some (c.state+word (c.q.start+pos+32),8))) t3 t4 := by
    apply h3.recorded
    change event c.base 36 ((t3.regs.get? .x5).map (fun x => (x + 32#64,8))) = _
    rw [ptr3,Option.map_some,eq3]
  refine ⟨t4,edge0 (edge1 (edge2 (edge3 (.done _)))),⟨⟨l4,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,w3.same (u:=t4) rfl⟩,?_⟩
  all_goals simp (disch := decide) only [t4,t3,t2,t1,advance_other,store_other,h.state,h.req,h.ord,
    h.width,h.hd,h.cap,h.posReg,h.blk,h.nil,edits,applyEdits,List.foldl_cons,List.foldl_nil,Option.elim]
  rfl

end Libp2p.GSAlloc.RISCV64
