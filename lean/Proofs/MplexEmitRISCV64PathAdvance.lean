import Proofs.GSRpcRISCV64Shifts
import Proofs.MplexEmitRISCV64Words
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
variable {m n : Machine} {rs : List Record} {z : Spot}

theorem step_advance (e : Boundary c p s) (g : Cursor) (h : Chunk) (xs : List Chunk) :
    Progress c p s ⟨.advance h xs,g⟩ := by
  intro rs path ok t inv
  obtain ⟨f,agree,pc,sp,cur,ans⟩ := inv
  obtain ⟨k9,k18,k19,k20,k21,k22,k25,k26,ext⟩ := cur
  have l144 : Live c p s t 144 := f.live e pc
  change t.regs.get? .x19 = some (c.buffers.pos c.q g + Header.size c.q (dataHeader c.q g h)) at k19
  let m144 := t
  have queue : g.queue = h::xs := ok.1
  have cond : ¬g.room c.q < 17 := ok.2
  have ptr144 : m144.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m144,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
  have ok144 : c.readable (c.frame+152) 8 := .inl ⟨rfl,.inl (.inl ⟨152,by decide,by decide,rfl⟩)⟩
  have read144 : loadWord p m144 (c.frame+152) = (ChunkTake.count (take c.q g h)) := by
    change loadWord p t (c.frame+144+8) = ChunkTake.count (take c.q g h) at ans
    rw [BitVec.add_assoc] at ans
    exact ans
  let m145 := advanceRegister c.base 144 m144 .x10 ((ChunkTake.count (take c.q g h)))
  obtain ⟨h144,l145⟩ := l144.load (j:=145) (ptr:=c.frame) (a:=c.frame+152) (word:=(ChunkTake.count (take c.q g h))) e
    (.Regidx 2) (.Regidx 10) 152 .x10 id rfl ok144 (alignRead e ok144) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr144))
    read144 put10 rfl (by decide) rfl
  have r144 : Recorded c (event c.base 144 (some (c.frame+152,8))) m144 m145 := by
    apply h144.recorded
    change event c.base 144 ((m144.regs.get? .x2).map (fun y => (y + (152#64),8))) = _
    rw [ptr144]; rfl
  have lhs145 : m145.regs.get? .x19 = some ((c.buffers.pos c.q g + Header.size c.q (dataHeader c.q g h))) := by
    simp (disch := decide) only [m145,m144,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
  have rhs145 : m145.regs.get? .x10 = some ((ChunkTake.count (take c.q g h))) := by
    simp (disch := decide) only [m145,m144,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
  have ex145 := Observed.RISCV64.execute_add (prepared c.base 145 m145) _ (.Regidx 10) (.Regidx 19) (.Regidx 19) _ _
    (reg19 _ _ ((prepare_read (by decide)).trans lhs145)) (reg10 _ _ ((prepare_read (by decide)).trans rhs145)) (put19 _ _)
  let m146 := advanceRegister c.base 145 m145 .x19 ((c.buffers.pos c.q g + Header.size c.q (dataHeader c.q g h)) + (ChunkTake.count (take c.q g h)))
  obtain ⟨h145,l146⟩ := l145.writeReg (j:=146) e .x19 ((c.buffers.pos c.q g + Header.size c.q (dataHeader c.q g h)) + (ChunkTake.count (take c.q g h))) rfl (by decide) rfl ex145
  have r145 : Recorded c (event c.base 145) m145 m146 := h145.recorded rfl
  let m53 := redirect c.base 146 53 m146
  obtain ⟨h146,l53⟩ := jump146 e l146
  have r146 : Recorded c (event c.base 146) m146 m53 := h146.recorded rfl
  have seg : Segment c.base c.caller t (traceAt c.base c.state c.frame c.request c.actions c.receipt c.q ⟨.advance h xs,g⟩) m53 :=
    r144 (r145 (r146 (.done _)))
  have regs : registers c m53 (Edge.dst c.q ⟨.advance h xs,g⟩) := by
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,True.intro⟩
    · simp (disch := decide) only [m53,m146,m145,m144,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Addresses.pos,Cursor.pos,BitVec.add_assoc,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m53,m146,m145,m144,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Addresses.pos,Cursor.pos,BitVec.add_assoc,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m53,m146,m145,m144,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Addresses.pos,Cursor.pos,BitVec.add_assoc,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m53,m146,m145,m144,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Addresses.pos,Cursor.pos,BitVec.add_assoc,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m53,m146,m145,m144,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Addresses.pos,Cursor.pos,BitVec.add_assoc,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m53,m146,m145,m144,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Addresses.pos,Cursor.pos,BitVec.add_assoc,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m53,m146,m145,m144,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Addresses.pos,Cursor.pos,BitVec.add_assoc,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m53,m146,m145,m144,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Addresses.pos,Cursor.pos,BitVec.add_assoc,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
  refine ⟨m53,⟨m53,seg,rfl⟩,f.same l53.stable rfl,?_,l53.pc,?_,regs,True.intro⟩
  · rw [modelMove c p s _ _ ok rfl]
    simp only [edits,writer]
    exact Delta.same (P:=c.scratch) agree rfl
  · simp (disch := decide) only [m53,m146,m145,m144,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl

end Libp2p.MplexEmit.RISCV64
