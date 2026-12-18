import Proofs.GSRpcRISCV64Shifts
import Proofs.QuicEmitRISCV64Words
noncomputable section
namespace Libp2p.QuicEmit.RISCV64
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


attribute [local instance] stream_handlePlacement
attribute [local instance] qresetPlacement

open SeenFind (AtByte)
variable {m n : Machine} {rs : List Record} {z : Spot}

theorem step_tag (e : Boundary c p s) (g : Cursor) :
    Progress c p s ⟨.tag,g⟩ := by
  intro rs path ok t inv
  obtain ⟨f,agree,pc,sp,cur,ans⟩ := inv
  obtain ⟨k9,k18,k20,k21,k22,k25,ext⟩ := cur
  have l59 : Live c p s t 59 := f.live e pc
  let m59 := t
  have cond : (opening g).enough := ok
  have exreg : t.regs.get? .x19 = some (c.buffers.pos c.q g) := ext
  have valid : Ready c.q g := e.valid _ _ path
  have space : 32 ≤ g.room.toNat := reserveSize valid (r:=(opening g)) rfl cond
  have nonzero := notNull e valid (by omega)
  have ptr59 : m59.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m59,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg] <;> rfl
  have ok59 : c.readable (c.frame+120) 8 := ⟨rfl,.inl (.inl ⟨120,by decide,by decide,rfl⟩)⟩
  have read59 : loadWord p m59 (c.frame+120) = c.q.tag := by
    rw [sameRead p (show m59.mem = t.mem from rfl)]
    exact ans
  let m60 := advanceRegister c.base 59 m59 .x5 (c.q.tag)
  obtain ⟨h59,l60⟩ := l59.load (j:=60) (ptr:=c.frame) (a:=c.frame+120) (word:=c.q.tag) e
    (.Regidx 2) (.Regidx 5) 120 .x5 id rfl ok59 (alignRead e ok59) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr59))
    read59 put5 rfl (by decide) rfl
  have r59 : Recorded c (event c.base 59 (some (c.frame+120,8))) m59 m60 := by
    apply h59.recorded
    change event c.base 59 ((m59.regs.get? .x2).map (fun y => (y + (120#64),8))) = _
    rw [ptr59]; rfl
  have ptr60 : m60.regs.get? .x19 = some ((c.buffers.pos c.q g)) := by
    simp (disch := decide) only [m60,m59,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg,Addresses.pos,Addresses.events,Addresses.stream,Call.buffers,word,Cursor.pos,BitVec.add_assoc,BitVec.ofNat_add] <;> rfl
  have val60 : m60.regs.get? .x5 = some (c.q.tag) := by
    simp (disch := decide) only [m60,m59,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg] <;> rfl
  let m61 := storeAdvanced p c.base 60 m60 ((c.buffers.pos c.q g)+24) (c.q.tag)
  have ok60 : c.writable ((c.buffers.pos c.q g)+24) := .inr (.inr ⟨_,(recordField valid 24 (by decide) (by omega)),by simp [Call.buffers,Addresses.pos,Addresses.events,Addresses.stream,word,BitVec.ofNat_add,BitVec.add_assoc]⟩)
  obtain ⟨h60,l61⟩ := l60.store (j:=61) (word:=c.q.tag) (ptr:=(c.buffers.pos c.q g)) (a:=(c.buffers.pos c.q g)+24) e
    (.Regidx 5) (.Regidx 19) 24 rfl ok60 (alignWrite e ok60) rfl
    (reg19 _ _ ((prepare_read (by decide)).trans ptr60))
    (reg5 _ _ ((prepare_read (by decide)).trans val60)) rfl
  have r60 : Recorded c (event c.base 60 (some ((c.buffers.pos c.q g)+24,8))) m60 m61 := by
    apply h60.recorded
    change event c.base 60 ((m60.regs.get? .x19).map (fun y => (y + (24#64),8))) = _
    rw [ptr60]; rfl
  have prior60 : Delta p c.rest t m60 := (Delta.refl p c.rest t).same rfl
  have delta60 : Delta p c.rest t m61 :=
    (Delta.set e prior60 ok60 (by intro a ha; apply Or.inr; apply Or.inl; apply statePart e (recordField valid 24 (by decide) (by omega)); simpa [Call.buffers,Addresses.pos,Addresses.events,Addresses.stream,word,BitVec.ofNat_add,BitVec.add_assoc] using ha) (c.q.tag)).same rfl
  have src61 : m61.regs.get? .x21 = some (g.flags) := by
    simp (disch := decide) only [m61,m60,m59,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg] <;> rfl
  have ex61 := ShellSize.RISCV64.execute_andi (prepared c.base 61 m61) _ (.Regidx 21) (.Regidx 21) 4093 _
    (reg21 _ _ ((prepare_read (by decide)).trans src61)) (put21 _ _)
  let m62 := advanceRegister c.base 61 m61 .x21 (g.flags &&& 18446744073709551613#64)
  obtain ⟨h61,l62⟩ := l61.writeReg (j:=62) e .x21 (g.flags &&& 18446744073709551613#64) rfl (by decide) rfl ex61
  have r61 : Recorded c (event c.base 61) m61 m62 := h61.recorded rfl
  have seg : Segment c.base c.caller t (traceAt c.base c.state c.frame c.request c.actions c.q ⟨.tag,g⟩) m62 :=
    r59 (r60 (r61 (.done _)))
  have regs : registers c m62 (Edge.dst c.q ⟨.tag,g⟩) := by
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,True.intro⟩
    · simp (disch := decide) only [m62,m61,m60,m59,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m62,m61,m60,m59,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m62,m61,m60,m59,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m62,m61,m60,m59,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m62,m61,m60,m59,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m62,m61,m60,m59,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg,Edge.dst,opened,bump,afterWrite] <;> rfl
  refine ⟨m62,⟨m62,seg,rfl⟩,f.more e l62.stable (delta60.same rfl),?_,l62.pc,?_,regs,True.intro⟩
  · rw [modelMove c p s _ _ ok rfl]
    exact Delta.same (P:=c.scratch) (agree.word ((c.buffers.pos c.q g)+24) (c.q.tag)) rfl
  · simp (disch := decide) only [m62,m61,m60,m59,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg] <;> rfl

end Libp2p.QuicEmit.RISCV64
