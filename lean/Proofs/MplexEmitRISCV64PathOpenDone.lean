import Proofs.MplexEmitRISCV64Send
import Proofs.MplexEmitRISCV64Branch
noncomputable section
namespace Libp2p.MplexEmit.RISCV64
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


open SeenFind (AtByte)
open MsPut.RISCV64 (writeByte)
open IdxFind.RISCV64 (reg28 put28 reg29 put29 reg30 put30 reg31 put31)
variable {m n : Machine} {rs : List Record} {z : Spot}

private theorem beginName (e : Boundary c p s) (g : Cursor)
    (f : Frame c p s t) (atLoop : afterWire c g (openHeader c.q) 113 (c.buffers.pos c.q g + Header.size c.q (openHeader c.q)) t) :
    ∃ y, Segment c.base c.caller t (block c.base c.state c.frame c.request c.actions c.receipt c.q g 0 0 [113, 114, 121]) y ∧ y.mem = t.mem ∧
      Frame c p s y ∧ atName c g (openHeader c.q) 122 (c.frame+112+word (name c.q).length-1) (c.buffers.pos c.q g + Header.size c.q (openHeader c.q)) (name c.q).length y := by
  obtain ⟨pc,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k10⟩ := atLoop
  have l113 : Live c p s t 113 := f.live e pc
  let m113 := t
  have src113 : m113.regs.get? .x10 = some ((c.buffers.pos c.q g + Header.size c.q (openHeader c.q))) := by
    simp (disch := decide) only [m113,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k10] <;> rfl
  have ex113 := Observed.RISCV64.execute_addi (prepared c.base 113 m113) _ (.Regidx 10) (.Regidx 19) 0 _
    (reg10 _ _ ((prepare_read (by decide)).trans src113)) (put19 _ _)
  let m114 := advanceRegister c.base 113 m113 .x19 ((c.buffers.pos c.q g + Header.size c.q (openHeader c.q)) + 0#64)
  obtain ⟨h113,l114⟩ := l113.writeReg (j:=114) e .x19 ((c.buffers.pos c.q g + Header.size c.q (openHeader c.q)) + 0#64) rfl (by decide) rfl ex113
  have r113 : Recorded c (event c.base 113) m113 m114 := h113.recorded rfl
  have lhs114 : m114.regs.get? .x23 = some ((openHeader c.q).kind) := by
    simp (disch := decide) only [m114,m113,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k10] <;> rfl
  have br114 := branch114 e l114 lhs114
  dsimp only at br114
  have test114 : (openHeader c.q).kind = 0#64 := rfl
  erw [if_pos test114] at br114
  let m121 := redirect c.base 114 121 m114
  obtain ⟨h114,l121⟩ := l114.taken (j:=121) e br114
  have r114 : Recorded c (event c.base 114) m114 m121 := h114.recorded rfl
  have src121 : m121.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m121,m114,m113,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k10] <;> rfl
  have ex121 := Observed.RISCV64.execute_addi (prepared c.base 121 m121) _ (.Regidx 2) (.Regidx 30) 112 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src121)) (put30 _ _)
  let m122 := advanceRegister c.base 121 m121 .x30 (c.frame + 112#64)
  obtain ⟨h121,l122⟩ := l121.writeReg (j:=122) e .x30 (c.frame + 112#64) rfl (by decide) rfl ex121
  have r121 : Recorded c (event c.base 121) m121 m122 := h121.recorded rfl
  have seg : Segment c.base c.caller t (block c.base c.state c.frame c.request c.actions c.receipt c.q g 0 0 [113, 114, 121]) m122 :=
    r113 (r114 (r121 (.done _)))
  refine ⟨m122,seg,rfl,f.same l122.stable rfl,l122.pc,?_⟩
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · simp (disch := decide) only [m122,m121,m114,m113,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k10] <;> rfl
  · simp (disch := decide) only [m122,m121,m114,m113,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k10] <;> rfl
  · simp (disch := decide) only [m122,m121,m114,m113,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k10] <;> rfl
  · simp (disch := decide) only [m122,m121,m114,m113,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k10] <;> rfl
  · simp (disch := decide) only [m122,m121,m114,m113,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k10] <;> rfl
  · simp (disch := decide) only [m122,m121,m114,m113,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k10] <;> rfl
  · simp (disch := decide) only [m122,m121,m114,m113,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k10] <;> rfl
  · simp (disch := decide) only [m122,m121,m114,m113,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k10] <;> rfl
  · simp (disch := decide) only [m122,m121,m114,m113,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k10] <;> rfl
  · simp (disch := decide) only [m122,m121,m114,m113,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k10] <;> rfl
  · simp (disch := decide) only [m122,m121,m114,m113,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k10] <;> rfl

private theorem endName (e : Boundary c p s) (g : Cursor)
    (f : Frame c p s t)
    (atLoop : atName c g (openHeader c.q) 128 (c.frame+112+word (name c.q).length-1-word (name c.q).length)
      (c.buffers.pos c.q g + Header.size c.q (openHeader c.q)+word (name c.q).length) 0 t) :
    ∃ y, Segment c.base c.caller t (block c.base c.state c.frame c.request c.actions c.receipt c.q g 0 0 [128, 129]) y ∧ y.mem = t.mem ∧
      Frame c p s y ∧ y.regs.get? .PC = some (sitePC c.base 53) ∧
      y.regs.get? .x2 = some c.frame ∧ registers c y (Edge.dst c.q ⟨.openDone,g⟩) := by
  obtain ⟨pc,k2,k9,k18,k20,k21,k22,k25,k26,k30,k19,k24⟩ := atLoop
  have l128 : Live c p s t 128 := f.live e pc
  let m128 := t
  have src128 : m128.regs.get? .x21 = some (g.flags) := by
    simp (disch := decide) only [m128,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k30,k19,k24] <;> rfl
  have ex128 := ShellSize.RISCV64.execute_andi (prepared c.base 128 m128) _ (.Regidx 21) (.Regidx 21) 4093 _
    (reg21 _ _ ((prepare_read (by decide)).trans src128)) (put21 _ _)
  let m129 := advanceRegister c.base 128 m128 .x21 (g.flags &&& 18446744073709551613#64)
  obtain ⟨h128,l129⟩ := l128.writeReg (j:=129) e .x21 (g.flags &&& 18446744073709551613#64) rfl (by decide) rfl ex128
  have r128 : Recorded c (event c.base 128) m128 m129 := h128.recorded rfl
  let m53 := redirect c.base 129 53 m129
  obtain ⟨h129,l53⟩ := jump129 e l129
  have r129 : Recorded c (event c.base 129) m129 m53 := h129.recorded rfl
  have seg : Segment c.base c.caller t (block c.base c.state c.frame c.request c.actions c.receipt c.q g 0 0 [128, 129]) m53 :=
    r128 (r129 (.done _))
  refine ⟨m53,seg,rfl,f.same l53.stable rfl,l53.pc,?_,?_⟩
  · simp (disch := decide) only [m53,m129,m128,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k30,k19,k24] <;> rfl
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩
    · simp (disch := decide) only [m53,m129,m128,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k30,k19,k24,Edge.dst,opened,current,Addresses.pos,Cursor.pos,BitVec.add_assoc] <;> rfl
    · simp (disch := decide) only [m53,m129,m128,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k30,k19,k24,Edge.dst,opened,current,Addresses.pos,Cursor.pos,BitVec.add_assoc] <;> rfl
    · simp (disch := decide) only [m53,m129,m128,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k30,k19,k24,Edge.dst,opened,current,Addresses.pos,Cursor.pos,BitVec.add_assoc] <;> rfl
    · simp (disch := decide) only [m53,m129,m128,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k30,k19,k24,Edge.dst,opened,current,Addresses.pos,Cursor.pos,BitVec.add_assoc] <;> rfl
    · simp (disch := decide) only [m53,m129,m128,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k30,k19,k24,Edge.dst,opened,current,Addresses.pos,Cursor.pos,BitVec.add_assoc] <;> rfl
    · simp (disch := decide) only [m53,m129,m128,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k30,k19,k24,Edge.dst,opened,current,Addresses.pos,Cursor.pos,BitVec.add_assoc] <;> rfl
    · simp (disch := decide) only [m53,m129,m128,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k30,k19,k24,Edge.dst,opened,current,Addresses.pos,Cursor.pos,BitVec.add_assoc] <;> rfl
    · simp (disch := decide) only [m53,m129,m128,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k30,k19,k24,Edge.dst,opened,current,Addresses.pos,Cursor.pos,BitVec.add_assoc] <;> rfl

theorem step_openDone (e : Boundary c p s) (g : Cursor) :
    Progress c p s ⟨.openDone,g⟩ := by
  intro rs path ok t inv
  obtain ⟨f,agree,pc,sp,⟨k9,k18,k19,k20,k21,k22,k25,k26,k23,k24⟩,ans⟩ := inv
  have valid : Ready c.q g := e.valid _ _ path
  have room : ¬g.room c.q < 48 := ok
  have fit : (g.pos c.q).toNat + (Header.bytes c.q (openHeader c.q)).length ≤ span c.q := by
    have := fitsSpace valid
    have size := headerBound c.q (openHeader c.q) (Nat.le_trans (Nat.le_trans (Nat.mod_le _ _) (nameBound c.q)) (by decide))
    have lim : ¬(g.room c.q).toNat < 48 := room
    omega
  have ctl : beforeWire c g (openHeader c.q) 96 t :=
    ⟨pc,sp,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24⟩
  obtain ⟨⟨saved,keyData,lenData⟩ ,names⟩ := ans
  obtain ⟨v,first,vm,sv,ov,ctrl⟩ := runWire e g (openHeader c.q) fit f ctl saved keyData lenData
  have space : (g.pos c.q).toNat+48 ≤ span c.q := by
    have := fitsSpace valid
    have lim : ¬(g.room c.q).toNat < 48 := room
    omega
  obtain ⟨w,a1,wm,sw,here⟩ := beginName e g sv ctrl
  obtain ⟨u,a2,um,su,ou,last⟩ := sendName e g space sw (ov.same wm) names here
  obtain ⟨y,a3,ym,sy,yp,ys,post⟩ := endName e g su last
  refine ⟨y,⟨y,((first.append a1).append a2).append a3,rfl⟩,sy,?_,yp,ys,post,True.intro⟩
  rw [modelMove c p s _ _ ok rfl]
  have same := (agree.bytesAt (c.buffers.pos c.q g) (Header.bytes c.q (openHeader c.q))).bytesAt
    (c.buffers.pos c.q g + Header.size c.q (openHeader c.q)) (name c.q)
  exact Delta.same (P:=c.scratch) same (ym.trans (um.trans (bytesSame (wm.trans vm) _ _)))

end Libp2p.MplexEmit.RISCV64
