import Proofs.ConnNewRISCV64Reads
noncomputable section
namespace Libp2p.ConnNew.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



private theorem execute_jump (s : Machine) (pc next target : Address) (imm : BitVec 21)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some next)
    (destination : pc + sign_extend (m := 64) imm = target) (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL imm (.Regidx 0)).run s = .ok (.Retire_Success ()) (put s .nextPC target) := by
  have nr : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next atNext
  have zr (m : Machine) : (wX_bits (.Regidx 0) next).run m = .ok () m := rfl
  simp only [execute_JAL, run_bind, run_pure, nr, run_read s .PC pc atPC,
    destination, Discv5.RISCV64.LinuxRAM.permit_jump s _ aligned compressed, zr]


theorem jump40 (e : Boundary c p s) (l : Live c p s t 40) :
    (executeScalar (siteAt 40).scalar).run (prepared c.base 40 t) = .ok (.Retire_Success ())
      (put (prepared c.base 40 t) .nextPC (sitePC c.base 58)) := by
  have cur : (prepared c.base 40 t).regs.get? .PC = some (sitePC c.base 40) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 40 + sign_extend (m := 64) (72#21) = sitePC c.base 58 := by
    change c.base + 160#64 + (72#64) = c.base + 232#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump _ _ _ _ (72#21) cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 232 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1

theorem execute_srli (s after : Machine) (src dst : regidx) (value : BitVec 64)
    (read : (rX_bits src).run s = .ok value s)
    (write : (wX_bits dst ((value >>> (32 : Nat)))).run s = .ok () after) :
    (execute_SHIFTIOP 32 src dst .SRLI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  have bits : Sail.shift_bits_right value
      (Sail.BitVec.extractLsb (32 : BitVec 6) (Int.ofNat Functions.log2_xlen - 1).toNat 0) = (value >>> (32 : Nat)) := by rfl
  erw [bits]
  erw [write]
  rfl


theorem execute_slli (s after : Machine) (src dst : regidx) (value : BitVec 64)
    (read : (rX_bits src).run s = .ok value s)
    (write : (wX_bits dst ((value <<< (32 : Nat)))).run s = .ok () after) :
    (execute_SHIFTIOP 32 src dst .SLLI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  have bits : Sail.shift_bits_left value
      (Sail.BitVec.extractLsb (32 : BitVec 6) (Int.ofNat Functions.log2_xlen - 1).toNat 0) = (value <<< (32 : Nat)) := by rfl
  erw [bits]
  erw [write]
  rfl


theorem lowMask (x : Word) : (x <<< 32) >>> 32 = x &&& 0xffffffff#64 := by
  have mask : ∀ i : Fin 64, (0xffffffff#64).getLsbD i.val = decide (i.val < 32) := by decide +kernel
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_and]
  rw [show (0xffffffff#64).getLsbD i = decide (i < 32) from mask ⟨i,hi⟩]
  have low : ¬32 + i < 32 := by omega
  by_cases h : i < 32
  · simp [h,low,show 32 + i < 64 by omega]
  · simp [h,show ¬32 + i < 64 by omega]

def failed (c : Call) (p : Mapping) (m : Machine) :=
  storeWord p (storeWord p m c.row (header c.q &&& 0xffffffff)) c.actions 0

theorem releaseSlot (e : Boundary c p s) (l34 : Live c p s t 34)
    (mem : t.mem = (buffer c p (checked c p s)).mem) (nz : slot c.q ≠ 0)
    (sp : t.regs.get? .x2 = some c.frame) (state : t.regs.get? .x10 = some c.state)
    (out : t.regs.get? .x12 = some c.actions) (row : t.regs.get? .x13 = some (slot c.q)) :
    ∃ u, SegmentAt c t (release c) u ∧ Live c p s u 58 ∧
      u.mem = (failed c p (buffer c p (checked c p s))).mem ∧ u.regs.get? .x2 = some c.frame := by
  let m34 := t
  have lhs34 : m34.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m34,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,sp,state,out,row]
  have rhs34 : m34.regs.get? .x13 = some (slot c.q) := by
    simp (disch := decide) only [m34,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,sp,state,out,row]
  have ex34 := Observed.RISCV64.execute_add (prepared c.base 34 m34) _ (.Regidx 13) (.Regidx 10) (.Regidx 13) _ _
    (reg10 _ _ ((prepare_read (by decide)).trans lhs34)) (reg13 _ _ ((prepare_read (by decide)).trans rhs34)) (put13 _ _)
  let m35 := advanceRegister c.base 34 m34 .x13 (c.row)
  obtain ⟨h34,l35⟩ := l34.writeReg (j:=35) e .x13 (c.row) rfl (by decide) rfl ex34
  have r34 : Recorded c (event c.base 34) m34 m35 := h34.recorded rfl
  have ptr35 : m35.regs.get? .x13 = some (c.row) := by
    simp (disch := decide) only [m35,m34,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,sp,state,out,row]
  have ok35 : c.readable (c.row) 8 := ⟨rfl,.inl (headerW e nz)⟩
  have read35 : loadWord p m35 (c.row) = header c.q := by
    rw [sameRead p (show m35.mem = (buffer c p (checked c p s)).mem from mem)]; exact heapHeader e nz
  let m36 := advanceRegister c.base 35 m35 .x14 (header c.q)
  obtain ⟨h35,l36⟩ := l35.load (j:=36) (ptr:=c.row) (a:=c.row) (word:=header c.q) e
    (.Regidx 13) (.Regidx 14) 0 .x14 id rfl ok35 (alignRead e ok35) (BitVec.add_zero _)
    (reg13 _ _ ((prepare_read (by decide)).trans ptr35))
    read35 put14 rfl (by decide) rfl
  have r35 : Recorded c (event c.base 35 (some (c.row,8))) m35 m36 := by
    apply h35.recorded
    change event c.base 35 ((m35.regs.get? .x13).map (fun y => (y + (0#64),8))) = _
    rw [ptr35]; simp
  have ex36 := execute_slli (prepared c.base 36 m36) _ (.Regidx 14) (.Regidx 14) _
    (reg14 _ _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))) (put14 _ _)
  let m37 := advanceRegister c.base 36 m36 .x14 (header c.q <<< 32)
  obtain ⟨h36,l37⟩ := l36.writeReg (j:=37) e .x14 (header c.q <<< 32) rfl (by decide) rfl ex36
  have r36 : Recorded c (event c.base 36) m36 m37 := h36.recorded rfl
  have ex37 := execute_srli (prepared c.base 37 m37) _ (.Regidx 14) (.Regidx 14) _
    (reg14 _ _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))) (put14 _ _)
  let m38 := advanceRegister c.base 37 m37 .x14 ((header c.q <<< 32) >>> 32)
  obtain ⟨h37,l38⟩ := l37.writeReg (j:=38) e .x14 ((header c.q <<< 32) >>> 32) rfl (by decide) rfl ex37
  have r37 : Recorded c (event c.base 37) m37 m38 := h37.recorded rfl
  have ptr38 : m38.regs.get? .x13 = some (c.row) := by
    simp (disch := decide) only [m38,m37,m36,m35,m34,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,sp,state,out,row,lowMask]
  have val38 : m38.regs.get? .x14 = some (header c.q &&& 0xffffffff#64) := by
    simp (disch := decide) only [m38,m37,m36,m35,m34,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,sp,state,out,row,lowMask]
  let m39 := storeAdvanced p c.base 38 m38 (c.row) (header c.q &&& 0xffffffff)
  obtain ⟨h38,l39⟩ := l38.store (j:=39) (word:=header c.q &&& 0xffffffff) (ptr:=c.row) (a:=c.row) e
    (.Regidx 14) (.Regidx 13) 0 rfl (headerW e nz) (alignWrite e (headerW e nz)) (BitVec.add_zero _)
    (reg13 _ _ ((prepare_read (by decide)).trans ptr38))
    (reg14 _ _ ((prepare_read (by decide)).trans val38)) rfl
  have r38 : Recorded c (event c.base 38 (some (c.row,8))) m38 m39 := by
    apply h38.recorded
    change event c.base 38 ((m38.regs.get? .x13).map (fun y => (y + (0#64),8))) = _
    rw [ptr38]; simp
  have ptr39 : m39.regs.get? .x12 = some (c.actions) := by
    simp (disch := decide) only [m39,m38,m37,m36,m35,m34,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,sp,state,out,row,lowMask]
  let m40 := storeAdvanced p c.base 39 m39 (c.actions) (0)
  obtain ⟨h39,l40⟩ := l39.store (j:=40) (word:=0) (ptr:=c.actions) (a:=c.actions) e
    (.Regidx 0) (.Regidx 12) 0 rfl (outputW c) (alignWrite e (outputW c)) (BitVec.add_zero _)
    (reg12 _ _ ((prepare_read (by decide)).trans ptr39))
    rfl rfl
  have r39 : Recorded c (event c.base 39 (some (c.actions,8))) m39 m40 := by
    apply h39.recorded
    change event c.base 39 ((m39.regs.get? .x12).map (fun y => (y + (0#64),8))) = _
    rw [ptr39]; simp
  let m41 := redirect c.base 40 58 m40
  obtain ⟨h40,l41⟩ := l40.taken e (jump40 e l40)
  have r40 : Recorded c (event c.base 40) m40 m41 := h40.recorded rfl
  refine ⟨m41,r34 (r35 (r36 (r37 (r38 (r39 (r40 (.done _))))))),l41,?_,?_⟩
  · exact storeEq (storeEq mem c.row (header c.q &&& 0xffffffff) p) c.actions 0 p
  · simp (disch := decide) only [m41,m40,m39,m38,m37,m36,m35,m34,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,sp,state,out,row,lowMask]

end Libp2p.ConnNew.RISCV64
