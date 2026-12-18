import Proofs.MplexEmitRISCV64Wire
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

private theorem finishWire (e : Boundary c p s) (g : Cursor) (h : Chunk) (xs : List Chunk)
    (f : Frame c p s t) (atLoop : afterWire c g (dataHeader c.q g h) 113 (c.buffers.pos c.q g + Header.size c.q (dataHeader c.q g h)) t) :
    ∃ y, Segment c.base c.caller t (block c.base c.state c.frame c.request c.actions c.receipt c.q g 0 0 [113, 114, 115, 116]) y ∧ y.mem = t.mem ∧
      Frame c p s y ∧ y.regs.get? .PC = some (sitePC c.base 130) ∧
      y.regs.get? .x2 = some c.frame ∧ registers c y (Edge.dst c.q ⟨.publish h xs,g⟩) := by
  obtain ⟨pc,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k10⟩ := atLoop
  have l113 : Live c p s t 113 := f.live e pc
  let m113 := t
  have src113 : m113.regs.get? .x10 = some ((c.buffers.pos c.q g + Header.size c.q (dataHeader c.q g h))) := by
    simp (disch := decide) only [m113,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k10] <;> rfl
  have ex113 := Observed.RISCV64.execute_addi (prepared c.base 113 m113) _ (.Regidx 10) (.Regidx 19) 0 _
    (reg10 _ _ ((prepare_read (by decide)).trans src113)) (put19 _ _)
  let m114 := advanceRegister c.base 113 m113 .x19 ((c.buffers.pos c.q g + Header.size c.q (dataHeader c.q g h)) + 0#64)
  obtain ⟨h113,l114⟩ := l113.writeReg (j:=114) e .x19 ((c.buffers.pos c.q g + Header.size c.q (dataHeader c.q g h)) + 0#64) rfl (by decide) rfl ex113
  have r113 : Recorded c (event c.base 113) m113 m114 := h113.recorded rfl
  have lhs114 : m114.regs.get? .x23 = some ((dataHeader c.q g h).kind) := by
    simp (disch := decide) only [m114,m113,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k10] <;> rfl
  have br114 := branch114 e l114 lhs114
  dsimp only at br114
  have test114 : ¬((dataHeader c.q g h).kind = 0#64) := by rcases sideCases g.flags with hbit|hbit <;> simp [side,hbit,dataHeader,closeHeader,resetHeader]
  erw [if_neg test114] at br114
  let m115 := proceed c.base 114 m114
  obtain ⟨h114,l115⟩ := l114.fall (j:=115) e rfl br114
  have r114 : Recorded c (event c.base 114) m114 m115 := h114.recorded rfl
  have ex115 := Observed.RISCV64.execute_addi (prepared c.base 115 m115) _ (.Regidx 0) (.Regidx 5) 3 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 115 m115) = .ok 0#64 _ from rfl) (put5 _ _)
  let m116 := advanceRegister c.base 115 m115 .x5 (3#64)
  obtain ⟨h115,l116⟩ := l115.writeReg (j:=116) e .x5 (3#64) rfl (by decide) rfl ex115
  have r115 : Recorded c (event c.base 115) m115 m116 := h115.recorded rfl
  have lhs116 : m116.regs.get? .x23 = some ((dataHeader c.q g h).kind) := by
    simp (disch := decide) only [m116,m115,m114,m113,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k10] <;> rfl
  have rhs116 : m116.regs.get? .x5 = some ((3#64)) := by
    simp (disch := decide) only [m116,m115,m114,m113,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k10] <;> rfl
  have br116 := branch116 e l116 lhs116 rhs116
  dsimp only at br116
  have test116 : ((dataHeader c.q g h).kind).toNat < ((3#64)).toNat := by rcases sideCases g.flags with hbit|hbit <;> simp [side,hbit,dataHeader,closeHeader,resetHeader]
  erw [if_pos test116] at br116
  let m130 := redirect c.base 116 130 m116
  obtain ⟨h116,l130⟩ := l116.taken (j:=130) e br116
  have r116 : Recorded c (event c.base 116) m116 m130 := h116.recorded rfl
  have seg : Segment c.base c.caller t (block c.base c.state c.frame c.request c.actions c.receipt c.q g 0 0 [113, 114, 115, 116]) m130 :=
    r113 (r114 (r115 (r116 (.done _))))
  refine ⟨m130,seg,rfl,f.same l130.stable rfl,l130.pc,?_,?_⟩
  · simp (disch := decide) only [m130,m116,m115,m114,m113,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k10] <;> rfl
  · refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
    · simp (disch := decide) only [m130,m116,m115,m114,m113,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k10,Edge.dst,resetCursor,finCursor,current,Addresses.pos,Cursor.pos,BitVec.add_assoc] <;> rfl
    · simp (disch := decide) only [m130,m116,m115,m114,m113,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k10,Edge.dst,resetCursor,finCursor,current,Addresses.pos,Cursor.pos,BitVec.add_assoc] <;> rfl
    · simp (disch := decide) only [m130,m116,m115,m114,m113,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k10,Edge.dst,resetCursor,finCursor,current,Addresses.pos,Cursor.pos,BitVec.add_assoc] <;> rfl
    · simp (disch := decide) only [m130,m116,m115,m114,m113,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k10,Edge.dst,resetCursor,finCursor,current,Addresses.pos,Cursor.pos,BitVec.add_assoc] <;> rfl
    · simp (disch := decide) only [m130,m116,m115,m114,m113,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k10,Edge.dst,resetCursor,finCursor,current,Addresses.pos,Cursor.pos,BitVec.add_assoc] <;> rfl
    · simp (disch := decide) only [m130,m116,m115,m114,m113,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k10,Edge.dst,resetCursor,finCursor,current,Addresses.pos,Cursor.pos,BitVec.add_assoc] <;> rfl
    · simp (disch := decide) only [m130,m116,m115,m114,m113,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k10,Edge.dst,resetCursor,finCursor,current,Addresses.pos,Cursor.pos,BitVec.add_assoc] <;> rfl
    · simp (disch := decide) only [m130,m116,m115,m114,m113,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k10,Edge.dst,resetCursor,finCursor,current,Addresses.pos,Cursor.pos,BitVec.add_assoc] <;> rfl
    · simp (disch := decide) only [m130,m116,m115,m114,m113,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k10,Edge.dst,resetCursor,finCursor,current,Addresses.pos,Cursor.pos,BitVec.add_assoc] <;> rfl

theorem step_publish (e : Boundary c p s) (g : Cursor) (h : Chunk) (xs : List Chunk) :
    Progress c p s ⟨.publish h xs,g⟩ := by
  intro rs path ok t inv
  obtain ⟨f,agree,pc,sp,⟨k9,k18,k19,k20,k21,k22,k25,k26,k23,k24⟩,ans⟩ := inv
  have valid : Ready c.q g := e.valid _ _ path
  have room : ¬g.room c.q < 17 := ok.2
  have fit : (g.pos c.q).toNat + (Header.bytes c.q (dataHeader c.q g h)).length ≤ span c.q := by
    have := dataFits valid h room
    omega
  have ctl : beforeWire c g (dataHeader c.q g h) 96 t :=
    ⟨pc,sp,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24⟩
  obtain ⟨saved,keyData,lenData⟩ := ans
  obtain ⟨v,first,vm,sv,ov,ctrl⟩ := runWire e g (dataHeader c.q g h) fit f ctl saved keyData lenData
  obtain ⟨y,tail,ym,sy,yp,ys,post⟩ := finishWire e g h xs sv ctrl
  refine ⟨y,⟨y,first.append tail,rfl⟩,sy,?_,yp,ys,post,True.intro⟩
  rw [modelMove c p s _ _ ok rfl]
  exact Delta.same (P:=c.scratch) (agree.bytesAt (c.buffers.pos c.q g) (Header.bytes c.q (dataHeader c.q g h))) (ym.trans vm)

end Libp2p.MplexEmit.RISCV64
