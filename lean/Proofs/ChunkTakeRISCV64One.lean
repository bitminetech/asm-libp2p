import Proofs.ChunkTakeRISCV64Held
noncomputable section
namespace Libp2p.ChunkTake.RISCV64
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



open MsPut.RISCV64 (writeByte byte_congr)

theorem one (e : Boundary c p s) {src dst : Word} {n : Nat} {m : Machine}
    (h : Held c p s t src dst (n+1) m) (delta : Delta p (work c) s m)
    (nz : word (n+1) ≠ 0#64) (ha : c.borrowed src) (hb : c.payload dst) :
    ∃ u, Segment c.base c.caller t (copyStep c src dst) u ∧
      Held c p s u (src+1) (dst+1) n (writeByte p m dst ((p.view s).byteAt src)) := by
  let m15 := t
  obtain ⟨l15,st,arg,sp,ch,len,sent,total,srcReg,dstReg,num,mem⟩ := h

  have diff := delta.same mem
  have br := branch15 e l15 num
  simp only [if_neg nz] at br
  let m16 := proceed c.base 15 m15
  obtain ⟨h15,l16⟩ := l15.fall (j:=16) e rfl br
  have r15 : Recorded c (event c.base 15) m15 m16 := h15.recorded rfl
  have src16 : m16.regs.get? .x13 = some src := (proceeded _ _ _ _ (by decide) (by decide)).trans srcReg
  let x := (p.view s).byteAt src
  let m17 := advanceRegister c.base 16 m16 .x6 (x.setWidth 64)
  obtain ⟨r16,l17⟩ := byteRead (x:=x) e l16 ha rfl src16 (diff.same rfl)
  have src17 : m17.regs.get? .x6 = some (x.setWidth 64) := advance_known _ _ _ _ _ (by decide)
  have dst17 : m17.regs.get? .x12 = some dst := by
    simp (disch := decide) only [m17,m16,m15,advance_other,proceeded,dstReg]
  let m18 := stored c p 17 m17 dst ((x.setWidth 64).truncate 8)
  obtain ⟨h17,l18⟩ := byteWrite (j:=18) (v:=x.setWidth 64) e l17 hb dst17 (.Regidx 6)
    (reg6 _ _ ((prepare_read (by decide)).trans src17)) rfl rfl (diff.same rfl)
  have r17 : Recorded c (event c.base 17 (some (dst,1))) m17 m18 := by
    apply h17.recorded
    change event c.base 17 ((m17.regs.get? .x12).map (fun x => (x + 0#64,1))) = _
    rw [dst17]; simp
  have v18 : m18.regs.get? .x13 = some (src) := by
    simp (disch := decide) only [m18,m17,m16,go_other,proceeded,redirected,advance_other,store_other,advance_known,m15,stored_other,srcReg]
  have add18 := Observed.RISCV64.execute_addi (prepared c.base 18 m18) _
    (.Regidx 13) (.Regidx 13) (1) (src) (reg13 _ _ ((prepare_read (by decide)).trans v18)) (put13 _ _)
  let m19 := advanceRegister c.base 18 m18 .x13 (src+1)
  obtain ⟨h18,l19⟩ := l18.writeReg (j:=19) e .x13 (src+1) rfl (by decide) rfl add18
  have r18 : Recorded c (event c.base 18) m18 m19 := h18.recorded rfl
  have v19 : m19.regs.get? .x12 = some (dst) := by
    simp (disch := decide) only [m19,m18,m17,m16,go_other,proceeded,redirected,advance_other,store_other,advance_known,m15,stored_other,dstReg]
  have add19 := Observed.RISCV64.execute_addi (prepared c.base 19 m19) _
    (.Regidx 12) (.Regidx 12) (1) (dst) (reg12 _ _ ((prepare_read (by decide)).trans v19)) (put12 _ _)
  let m20 := advanceRegister c.base 19 m19 .x12 (dst+1)
  obtain ⟨h19,l20⟩ := l19.writeReg (j:=20) e .x12 (dst+1) rfl (by decide) rfl add19
  have r19 : Recorded c (event c.base 19) m19 m20 := h19.recorded rfl
  have v20 : m20.regs.get? .x5 = some (word (n+1)) := by
    simp (disch := decide) only [m20,m19,m18,m17,m16,go_other,proceeded,redirected,advance_other,store_other,advance_known,m15,stored_other,num]
  have add20 := Observed.RISCV64.execute_addi (prepared c.base 20 m20) _
    (.Regidx 5) (.Regidx 5) (-1) (word (n+1)) (reg5 _ _ ((prepare_read (by decide)).trans v20)) (put5 _ _)
  have dec : word (n+1) + sign_extend (m:=64) (-1#12) = word n := by
    rw [show sign_extend (m:=64) (-1#12) = -1#64 from rfl]
    simp [word,HeapFree.word,BitVec.ofNat_add,BitVec.add_assoc]
  erw [dec] at add20
  let m21 := advanceRegister c.base 20 m20 .x5 (word n)
  obtain ⟨h20,l21⟩ := l20.writeReg (j:=21) e .x5 (word n) rfl (by decide) rfl add20
  have r20 : Recorded c (event c.base 20) m20 m21 := h20.recorded rfl

  let m22 := redirect c.base 21 15 m21
  obtain ⟨h21,l22⟩ := l21.taken (j:=15) e (branch21 e l21)
  have r21 : Recorded c (event c.base 21) m21 m22 := h21.recorded rfl
  have written : m22.mem = (writeByte p m dst x).mem := by
    change (writeByte p t dst ((x.setWidth 64).truncate 8)).mem = _
    rw [show (x.setWidth 64).truncate 8 = x by simp]
    exact byte_congr mem
  refine ⟨m22,r15 ( r16 ( r17 ( r18 ( r19 ( r20 ( r21 ( .done _))))))),⟨l22,?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, written⟩⟩
  all_goals simp (disch := decide) only [m22,m21,m20,m19,m18,m17,m16,go_other,proceeded,redirected,advance_other,store_other,advance_known,m15,stored_other,st,arg,sp,ch,len,sent,total]

end Libp2p.ChunkTake.RISCV64
