import Proofs.GSRpcRISCV64Held
noncomputable section
namespace Libp2p.GSRpc.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



def Returned (c : Call) (p : Mapping) (s t : Machine) :=
  Live c p s t 16 ∧ t.regs.get? .x2 = some c.frame ∧ t.mem = (allocated c p s).mem

theorem invest (e : Boundary c p s) (h : Staged c p s t) :
    ∃ u, GSAlloc.RISCV64.Run c.leaf t u ∧ Returned c p s u := by
  obtain ⟨u,g,⟨st,pc,_,mem⟩,_⟩ := GSAlloc.RISCV64.verified (boundary e h)
  have mu : u.mem = (allocated c p s).mem :=
    mem.trans (GSAlloc.RISCV64.sameWrites p c.state c.input h.mem (GSAlloc.reference c.q.heap))
  exact ⟨u,g,⟨h.stable.callee st,keepImage e ((ownedDelta e).same mu) (fun _ z => z),pc⟩,
    (st.registers .x2 rfl).trans h.sp,mu⟩

theorem checkChunkRun (e : Boundary c p s) (h : Returned c p s t) :
    ∃ u, Segment c.base c.caller t (checkChunk c) u ∧
      Ready c p s u (if chunk c.q = 0 then 47 else 19) (chunk c.q) (allocated c p s) := by
  let m16 := t
  obtain ⟨l16,sp,mem⟩ := h
  have read16 : loadWord p m16 (c.frame+16) = c.input := by
    rw [sameRead p mem]; exact (pointers e).2
  have p16 : m16.regs.get? .x2 = some (c.frame) := sp
  have ok16 : c.readable (c.frame+16) 8 := ⟨rfl,(.inl (.inl (.inr (.inr rfl))))⟩
  let m17 := advanceRegister c.base 16 m16 .x11 (c.input)
  obtain ⟨h16,l17⟩ := l16.load (j:=17) (ptr:=c.frame) (a:=c.frame+16) (word:=c.input) e
    (.Regidx 2) (.Regidx 11) 16 .x11 id rfl ok16 (alignRead e ok16) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p16)) read16 put11 rfl (by decide) rfl
  have r16 : Recorded c (event c.base 16 (some (c.frame+16,8))) m16 m17 := by
    apply h16.recorded
    change event c.base 16 ((m16.regs.get? .x2).map (fun x => (x + (16#64),8))) = _
    rw [p16]; rfl
  have mem17 : m17.mem = (allocated c p s).mem := mem
  have read17 : loadWord p m17 c.input = chunk c.q := by
    rw [sameRead p mem17]; exact receipt e
  have p17 : m17.regs.get? .x11 = some (c.input) := advance_known _ _ _ _ _ (by decide)
  have ok17 : c.readable (c.input) 8 := ⟨rfl,(.inl (.inr (.inl (.inl rfl))))⟩
  let m18 := advanceRegister c.base 17 m17 .x12 (chunk c.q)
  obtain ⟨h17,l18⟩ := l17.load (j:=18) (ptr:=c.input) (a:=c.input) (word:=chunk c.q) e
    (.Regidx 11) (.Regidx 12) 0 .x12 id rfl ok17 (alignRead e ok17) (BitVec.add_zero _)
    (reg11 _ _ ((prepare_read (by decide)).trans p17)) read17 put12 rfl (by decide) rfl
  have r17 : Recorded c (event c.base 17 (some (c.input,8))) m17 m18 := by
    apply h17.recorded
    change event c.base 17 ((m17.regs.get? .x11).map (fun x => (x + (0#64),8))) = _
    rw [p17]; simp only [Option.map_some,BitVec.add_zero]
  have v18 : m18.regs.get? .x12 = some (chunk c.q) := advance_known _ _ _ _ _ (by decide)
  let m19 := go c.base 18 47 m18 (chunk c.q = 0)
  obtain ⟨h18,l19⟩ := l18.choose (j:=47) (k:=19) e rfl (chunk c.q = 0)
    (branch18 e l18 v18)
  have r18 : Recorded c (event c.base 18) m18 m19 := h18.recorded rfl
  refine ⟨m19,r16 ( r17 ( r18 ( .done _))),⟨l19,?_, ?_, ?_, (go_mem _ _ _ _ _).trans mem⟩⟩
  all_goals simp (disch := decide) only [m19,m18,m17,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m16,sp]

theorem prepareWriteRun (e : Boundary c p s)
    (h : Ready c p s t 19 (chunk c.q) (allocated c p s)) :
    ∃ u, Segment c.base c.caller t (prepareWrite c) u ∧
      Writing c p s u 24 c.origin (body c.q) (allocated c p s) := by
  let m19 := t
  obtain ⟨l19,sp,arg,xreg,mem⟩ := h
  have read19 : loadWord p m19 (c.frame+8) = c.state := by
    rw [sameRead p mem]; exact (pointers e).1
  have p19 : m19.regs.get? .x2 = some (c.frame) := sp
  have ok19 : c.readable (c.frame+8) 8 := ⟨rfl,(.inl (.inl (.inr (.inl rfl))))⟩
  let m20 := advanceRegister c.base 19 m19 .x13 (c.state)
  obtain ⟨h19,l20⟩ := l19.load (j:=20) (ptr:=c.frame) (a:=c.frame+8) (word:=c.state) e
    (.Regidx 2) (.Regidx 13) 8 .x13 id rfl ok19 (alignRead e ok19) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p19)) read19 put13 rfl (by decide) rfl
  have r19 : Recorded c (event c.base 19 (some (c.frame+8,8))) m19 m20 := by
    apply h19.recorded
    change event c.base 19 ((m19.regs.get? .x2).map (fun x => (x + (8#64),8))) = _
    rw [p19]; rfl
  have v20 : m20.regs.get? .x12 = some (chunk c.q) := by
    simp (disch := decide) only [m20,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m19,sp,arg,xreg]
  have add20 := Observed.RISCV64.execute_addi (prepared c.base 20 m20) _
    (.Regidx 12) (.Regidx 12) (24) (chunk c.q) (reg12 _ _ ((prepare_read (by decide)).trans v20)) (put12 _ _)
  let m21 := advanceRegister c.base 20 m20 .x12 (chunk c.q+24)
  obtain ⟨h20,l21⟩ := l20.writeReg (j:=21) e .x12 (chunk c.q+24) rfl (by decide) rfl add20
  have r20 : Recorded c (event c.base 20) m20 m21 := h20.recorded rfl
  have v21 : m21.regs.get? .x12 = some (chunk c.q+24) := by
    simp (disch := decide) only [m21,m20,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m19,sp,arg,xreg]
  have y21 : m21.regs.get? .x13 = some (c.state) := by
    simp (disch := decide) only [m21,m20,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m19,sp,arg,xreg]
  have add21 := Observed.RISCV64.execute_add (prepared c.base 21 m21) _
    (.Regidx 12) (.Regidx 13) (.Regidx 12) (c.state) (chunk c.q+24)
    (reg13 _ _ ((prepare_read (by decide)).trans y21))
    (reg12 _ _ ((prepare_read (by decide)).trans v21)) (put12 _ _)
  let m22 := advanceRegister c.base 21 m21 .x12 (c.origin)
  obtain ⟨h21,l22⟩ := l21.writeReg (j:=22) e .x12 (c.origin) rfl (by decide) rfl add21
  have r21 : Recorded c (event c.base 21) m21 m22 := h21.recorded rfl
  have mem22 : m22.mem = (allocated c p s).mem := mem
  have read22 : loadWord p m22 (c.input+32) = body c.q := by
    rw [sameRead p mem22]; exact bodyRead e
  have p22 : m22.regs.get? .x11 = some (c.input) := by
    simp (disch := decide) only [m22,m21,m20,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m19,sp,arg,xreg]
  have ok22 : c.readable (c.input+32) 8 := ⟨rfl,(.inl (.inr (.inl (.inr (.inr rfl)))))⟩
  let m23 := advanceRegister c.base 22 m22 .x14 (body c.q)
  obtain ⟨h22,l23⟩ := l22.load (j:=23) (ptr:=c.input) (a:=c.input+32) (word:=body c.q) e
    (.Regidx 11) (.Regidx 14) 32 .x14 id rfl ok22 (alignRead e ok22) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p22)) read22 put14 rfl (by decide) rfl
  have r22 : Recorded c (event c.base 22 (some (c.input+32,8))) m22 m23 := by
    apply h22.recorded
    change event c.base 22 ((m22.regs.get? .x11).map (fun x => (x + (32#64),8))) = _
    rw [p22]; rfl
  have add23 := Observed.RISCV64.execute_addi (prepared c.base 23 m23) _
    (.Regidx 0) (.Regidx 16) (128) (0) rfl (put16 _ _)
  let m24 := advanceRegister c.base 23 m23 .x16 (128)
  obtain ⟨h23,l24⟩ := l23.writeReg (j:=24) e .x16 (128) rfl (by decide) rfl add23
  have r23 : Recorded c (event c.base 23) m23 m24 := h23.recorded rfl
  refine ⟨m24,r19 ( r20 ( r21 ( r22 ( r23 ( .done _))))),⟨l24,?_, ?_, ?_, ?_, ?_, ?_, mem⟩⟩
  all_goals simp (disch := decide) only [m24,m23,m22,m21,m20,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m19,sp,arg,xreg]

end Libp2p.GSRpc.RISCV64
