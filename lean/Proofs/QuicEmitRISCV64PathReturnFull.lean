import Proofs.GSRpcRISCV64Shifts
import Proofs.QuicEmitRISCV64Restore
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

theorem step_returnFull (e : Boundary c p s) (g : Cursor) :
    Progress c p s ⟨.returnFull,g⟩ := by
  intro rs path ok t inv
  obtain ⟨f,agree,pc,sp,cur,ans⟩ := inv
  obtain ⟨k9,k18,k20,k21,k22,k25,ext⟩ := cur
  have l160 : Live c p s t 160 := f.live e pc
  let m160 := t
  have exreg : t.regs.get? .x5 = some 1#64 := ext
  have valid : Ready c.q g := e.valid _ _ path
  have ptr160 : m160.regs.get? .x18 = some ((c.buffers.stream c.q)) := by
    simp (disch := decide) only [m160,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg,Addresses.pos,Addresses.events,Addresses.stream,Call.buffers,word,Cursor.pos,BitVec.add_assoc,BitVec.ofNat_add] <;> rfl
  have val160 : m160.regs.get? .x21 = some (g.flags) := by
    simp (disch := decide) only [m160,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg] <;> rfl
  let m161 := storeAdvanced p c.base 160 m160 ((c.buffers.stream c.q)+24) (g.flags)
  have ok160 : c.writable ((c.buffers.stream c.q)+24) := .inr (.inr ⟨_,(streamField c.q 24 (by decide) (by decide)),by simp [Call.buffers,Addresses.pos,Addresses.events,Addresses.stream,word,BitVec.ofNat_add,BitVec.add_assoc]⟩)
  obtain ⟨h160,l161⟩ := l160.store (j:=161) (word:=g.flags) (ptr:=(c.buffers.stream c.q)) (a:=(c.buffers.stream c.q)+24) e
    (.Regidx 21) (.Regidx 18) 24 rfl ok160 (alignWrite e ok160) rfl
    (reg18 _ _ ((prepare_read (by decide)).trans ptr160))
    (reg21 _ _ ((prepare_read (by decide)).trans val160)) rfl
  have r160 : Recorded c (event c.base 160 (some ((c.buffers.stream c.q)+24,8))) m160 m161 := by
    apply h160.recorded
    change event c.base 160 ((m160.regs.get? .x18).map (fun y => (y + (24#64),8))) = _
    rw [ptr160]; rfl
  have prior160 : Delta p c.rest t m160 := (Delta.refl p c.rest t).same rfl
  have delta160 : Delta p c.rest t m161 :=
    (Delta.set e prior160 ok160 (by intro a ha; apply Or.inr; apply Or.inl; apply statePart e (streamField c.q 24 (by decide) (by decide)); simpa [Call.buffers,Addresses.pos,Addresses.events,Addresses.stream,word,BitVec.ofNat_add,BitVec.add_assoc] using ha) (g.flags)).same rfl
  have ptr161 : m161.regs.get? .x20 = some (c.actions) := by
    simp (disch := decide) only [m161,m160,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg,Addresses.pos,Addresses.events,Addresses.stream,Call.buffers,word,Cursor.pos,BitVec.add_assoc,BitVec.ofNat_add] <;> rfl
  have val161 : m161.regs.get? .x5 = some (1) := by
    simp (disch := decide) only [m161,m160,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg] <;> rfl
  let m162 := storeAdvanced p c.base 161 m161 (c.actions) (1)
  have ok161 : c.writable (c.actions) := .inr (.inl ⟨0,by decide,by decide,by simp [word]⟩)
  obtain ⟨h161,l162⟩ := l161.store (j:=162) (word:=1) (ptr:=c.actions) (a:=c.actions) e
    (.Regidx 5) (.Regidx 20) 0 rfl ok161 (alignWrite e ok161) (BitVec.add_zero _)
    (reg20 _ _ ((prepare_read (by decide)).trans ptr161))
    (reg5 _ _ ((prepare_read (by decide)).trans val161)) rfl
  have r161 : Recorded c (event c.base 161 (some (c.actions,8))) m161 m162 := by
    apply h161.recorded
    change event c.base 161 ((m161.regs.get? .x20).map (fun y => (y + (0#64),8))) = _
    rw [ptr161]; simp
  have prior161 : Delta p c.rest t m161 := delta160.same rfl
  have delta161 : Delta p c.rest t m162 :=
    (Delta.set e prior161 ok161 (actionWord e) (1)).same rfl
  have next : Frame c p s m162 := f.more e l162.stable delta161
  have sp162 : m162.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m162,m161,m160,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg] <;> rfl
  obtain ⟨post,tail,final,mem⟩ := restore e g next l162 sp162
  have seg : Segment c.base c.caller t (traceAt c.base c.state c.frame c.request c.actions c.q ⟨.returnFull,g⟩) post :=
    r160 (r161 tail)
  refine ⟨post,⟨post,seg,rfl⟩,final,?_⟩
  rw [modelMove c p s _ _ ok rfl]
  exact Delta.same (P:=c.scratch) ((agree.word ((c.buffers.stream c.q)+24) (g.flags)).word (c.actions) (1)) mem

end Libp2p.QuicEmit.RISCV64
