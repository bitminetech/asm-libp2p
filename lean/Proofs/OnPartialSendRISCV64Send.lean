import Proofs.GSSendPartialRISCV64Equal
import Proofs.OnPartialSendRISCV64Matrix
noncomputable section
namespace Libp2p.OnPartialSend.RISCV64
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



theorem transmit (e : Boundary c p s) {f : Bool} (sel : selection c.q = some f)
    (l55 : Live c p s t 55) (mem : t.mem = (ready c p s).mem) (sp : t.regs.get? .x2 = some c.frame)
    (input : t.regs.get? .x11 = some (c.request+offset f)) :
    ∃ u v recd, Segment c.base c.caller t (sendPath c) u ∧ Piece c p u v (.transmit f) recd ∧
      Live c p s v 60 ∧ v.regs.get? .x2 = some c.frame ∧
      Delta p c.rest (spills c p s) v ∧ Matches c p s v := by
  let m55 := t
  have src : t.regs.get? .x11 = some (descriptor c.request c.q) := by
    rw [descriptor,descriptor_selected sel,input]
  have ptr55 : m55.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m55,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,src,BitVec.add_zero] <;> rfl
  have ok55 : c.readable (c.frame+56) 8  := ⟨rfl,.inl (ok56 c)⟩
  have read55 : loadWord p m55 (c.frame+56) = slotOffset c.q := by
    rw [sameRead p mem]; exact slotLoad e
  let m56 := advanceRegister c.base 55 m55 .x13 (slotOffset c.q)
  obtain ⟨h55,l56⟩ := l55.load (j:=56) (ptr:=c.frame) (a:=c.frame+56) (word:=slotOffset c.q) e
    (.Regidx 2) (.Regidx 13) 56 .x13 id rfl ok55 (alignRead e ok55) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr55))
    read55 put13 rfl (by decide) rfl
  have r55 : Recorded c (event c.base 55 (some (c.frame+56,8))) m55 m56 := by
    apply h55.recorded
    change event c.base 55 ((m55.regs.get? .x2).map (fun y => (y + (56#64),8))) = _
    rw [ptr55]; rfl
  have ptr56 : m56.regs.get? .x11 = some (descriptor c.request c.q) := by
    simp (disch := decide) only [m56,m55,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,src,BitVec.add_zero] <;> rfl
  have val56 : m56.regs.get? .x13 = some (slotOffset c.q) := by
    simp (disch := decide) only [m56,m55,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,src,BitVec.add_zero] <;> rfl
  let m57 := storeAdvanced p c.base 56 m56 (descriptor c.request c.q+40) (slotOffset c.q)
  have ok : c.writable (descriptor c.request c.q+40) := .inr rfl
  obtain ⟨h56,l57⟩ := l56.store (j:=57) (word:=slotOffset c.q)
    (ptr:=descriptor c.request c.q) (a:=descriptor c.request c.q+40) e
    (.Regidx 13) (.Regidx 11) 40 rfl ok (alignWrite e ok) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr56))
    (reg13 _ _ ((prepare_read (by decide)).trans val56)) rfl
  have r56 : Recorded c (event c.base 56 (some (descriptor c.request c.q+40,8))) m56 m57 := by
    apply h56.recorded
    change event c.base 56 ((m56.regs.get? .x11).map (fun y => (y + (40#64),8))) = _
    rw [ptr56]; rfl
  have mm : m57.mem = (submitted c p s).mem := storeEq mem _ _ p
  have after : Delta p c.rest (spills c p s) m57 := (submittedRest e).same mm
  have ptr57 : m57.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m57,m56,m55,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,src,BitVec.add_zero] <;> rfl
  have ok57 : c.readable (c.frame+16) 8  := ⟨rfl,.inl (ok16 c)⟩
  have read57 : loadWord p m57 (c.frame+16) = c.state := by
    exact keep16 e after
  let m58 := advanceRegister c.base 57 m57 .x10 (c.state)
  obtain ⟨h57,l58⟩ := l57.load (j:=58) (ptr:=c.frame) (a:=c.frame+16) (word:=c.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok57 (alignRead e ok57) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr57))
    read57 put10 rfl (by decide) rfl
  have r57 : Recorded c (event c.base 57 (some (c.frame+16,8))) m57 m58 := by
    apply h57.recorded
    change event c.base 57 ((m57.regs.get? .x2).map (fun y => (y + (16#64),8))) = _
    rw [ptr57]; rfl
  have ptr58 : m58.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m58,m57,m56,m55,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,src,BitVec.add_zero] <;> rfl
  have ok58 : c.readable (c.frame+32) 8  := ⟨rfl,.inl (ok32 c)⟩
  have read58 : loadWord p m58 (c.frame+32) = c.payload := by
    exact keep32 e (after.same rfl)
  let m59 := advanceRegister c.base 58 m58 .x12 (c.payload)
  obtain ⟨h58,l59⟩ := l58.load (j:=59) (ptr:=c.frame) (a:=c.frame+32) (word:=c.payload) e
    (.Regidx 2) (.Regidx 12) 32 .x12 id rfl ok58 (alignRead e ok58) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr58))
    read58 put12 rfl (by decide) rfl
  have r58 : Recorded c (event c.base 58 (some (c.frame+32,8))) m58 m59 := by
    apply h58.recorded
    change event c.base 58 ((m58.regs.get? .x2).map (fun y => (y + (32#64),8))) = _
    rw [ptr58]; rfl
  let m60 := enterSend c.base m59
  obtain ⟨h59,stable⟩ := transferSend e l59
  have r59 : Recorded c (event c.base 59) m59 m60 := h59.recorded rfl
  have args : Args c m60 (c.base+22064) (c.base+240) (c.request+offset f) := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_⟩
    · unfold m60; rw [enterSend,read_put_other _ _ _ _ (by decide),read_put,linkSend]
    all_goals simp (disch := decide) only [m60,m59,m58,m57,m56,m55,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,input,BitVec.add_zero] <;> rfl
  have ev : m60.regs.get? .x12 = some c.payload := by
    simp (disch := decide) only [m60,m59,m58,m57,m56,m55,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,input,BitVec.add_zero] <;> rfl
  have mem60 : m60.mem = (submitted c p s).mem := mm
  have entry := e.sendEntry f sel m60 stable args ev mem60
  obtain ⟨v,run,keep,pc,stack,_,_,result,foot⟩ := GSSendPartial.RISCV64.verified entry
  have st : Stable p m60 v :=
    ⟨keep.registers,keep.tags,keep.effects,keep.cycles,keep.choices,keep.ordinary⟩
  have ch : Delta p (sendCall c f).full m60 v := foot
  have mods := ((submittedRest e).same mem60).chain ch (fun _ h => .inr (e.sendSpace _ sel _ h))
  refine ⟨m60,v,_,r55 (r56 (r57 (r58 (r59 (.done _))))),⟨sel,entry,run,rfl⟩,
    ⟨stable.trans st,keepImage e (ownedChange e mods) (fun _ a => a),pc⟩,stack,mods,?_⟩
  rw [Matches,reference,sel]
  exact ⟨m60,args,ev,mem60,result,GSSendPartial.outcome (e.valid.packet _ sel)⟩

end Libp2p.OnPartialSend.RISCV64
