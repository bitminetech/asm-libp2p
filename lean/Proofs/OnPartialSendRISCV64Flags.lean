import Proofs.OnPartialSendRISCV64Ready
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



theorem flags (e : Boundary c p s) (l23 : Live c p s t 23) (mem : t.mem = (spills c p s).mem)
    (sp : t.regs.get? .x2 = some c.frame) (state : t.regs.get? .x10 = some c.state) (input : t.regs.get? .x11 = some c.request)
    (ix : t.regs.get? .x14 = some (peer c.q)) (sl : t.regs.get? .x15 = some (slotOffset c.q))
    (addr : t.regs.get? .x17 = some (peerAddr c.state c.q))
    (range : index c.q < c.q.peers.count) :
    ∃ u, Segment c.base c.caller t (flagsPath c) u ∧
      Live c p s u (if c.q.flags &&& 64 = 0#64 then 60 else 26) ∧
      u.mem = (spills c p s).mem ∧ u.regs.get? .x2 = some c.frame ∧ u.regs.get? .x10 = some c.state ∧ u.regs.get? .x11 = some c.request ∧
      u.regs.get? .x14 = some (peer c.q) ∧ u.regs.get? .x15 = some (slotOffset c.q) := by
  let m23 := t
  have spill : Delta p c.localMem.Contains s m23 := (spillChange e).same mem
  have ptr23 : m23.regs.get? .x17 = some (peerAddr c.state c.q) := by
    simp (disch := decide) only [m23,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,state,input,ix,sl,addr,BitVec.add_zero] <;> rfl
  have ok23 : c.readable (peerAddr c.state c.q+72) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨range,rfl⟩))))))))⟩
  have read23 : loadWord p m23 (peerAddr c.state c.q+72) = c.q.flags := by
    have he : peerAddr c.state c.q+72 = c.state + word (row c.q+72) := by
      rw [peerAddr,peerWord,BitVec.add_comm (_ * _) _,row]
      unfold word Peer.stride
      simp only [BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.add_assoc]; rfl
    have fits : row c.q + 72 + 8 ≤ c.q.key.extent := by
      have st := e.valid.peers.inState
      unfold row Peer.stride at *
      omega
    refine Eq.trans ?_ (e.inputs.capability range)
    rw [he]
    apply Delta.read e spill (fun _ g => .inl g) (fun _ g => .inr (.inl (statePart e fits g)))
    exact fun _ g => e.disjoint _ (statePart e fits g)
  let m24 := advanceRegister c.base 23 m23 .x16 (c.q.flags)
  obtain ⟨h23,l24⟩ := l23.load (j:=24) (ptr:=peerAddr c.state c.q) (a:=peerAddr c.state c.q+72) (word:=c.q.flags) e
    (.Regidx 17) (.Regidx 16) 72 .x16 id rfl ok23 (alignRead e ok23) rfl
    (reg17 _ _ ((prepare_read (by decide)).trans ptr23))
    read23 put16 rfl (by decide) rfl
  have r23 : Recorded c (event c.base 23 (some (peerAddr c.state c.q+72,8))) m23 m24 := by
    apply h23.recorded
    change event c.base 23 ((m23.regs.get? .x17).map (fun y => (y + (72#64),8))) = _
    rw [ptr23]; rfl
  have src24 : m24.regs.get? .x16 = some (c.q.flags) := by
    simp (disch := decide) only [m24,m23,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,state,input,ix,sl,addr,BitVec.add_zero] <;> rfl
  have ex24 := ShellSize.RISCV64.execute_andi (prepared c.base 24 m24) _ (.Regidx 16) (.Regidx 16) 64 _
    (reg16 _ _ ((prepare_read (by decide)).trans src24)) (put16 _ _)
  let m25 := advanceRegister c.base 24 m24 .x16 (c.q.flags &&& 64)
  obtain ⟨h24,l25⟩ := l24.writeReg (j:=25) e .x16 (c.q.flags &&& 64) rfl (by decide) rfl ex24
  have r24 : Recorded c (event c.base 24) m24 m25 := h24.recorded rfl
  have bl : m25.regs.get? .x16 = some (c.q.flags &&& 64) := by
    simp (disch := decide) only [m25,m24,m23,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,state,input,ix,sl,addr,BitVec.add_zero] <;> rfl
  let m26 := go c.base 25 60 m25 (c.q.flags &&& 64 = 0#64)
  obtain ⟨h25,l26⟩ := l25.choose (j:=60) (k:=26) e rfl (c.q.flags &&& 64 = 0#64) (branch25 e l25 bl)
  have r25 : Recorded c (event c.base 25) m25 m26 := h25.recorded rfl
  refine ⟨m26,r23 (r24 (r25 (.done _))),l26,(go_mem _ _ _ _ _).trans mem,?_,?_,?_,?_,?_⟩
  · simp (disch := decide) only [m26,m25,m24,m23,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,state,input,ix,sl,addr,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m26,m25,m24,m23,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,state,input,ix,sl,addr,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m26,m25,m24,m23,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,state,input,ix,sl,addr,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m26,m25,m24,m23,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,state,input,ix,sl,addr,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m26,m25,m24,m23,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,state,input,ix,sl,addr,BitVec.add_zero] <;> rfl

end Libp2p.OnPartialSend.RISCV64
