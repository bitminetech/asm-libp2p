import Proofs.GossipOutReadyRISCV64Resume
noncomputable section
namespace Libp2p.GossipOutReady.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

theorem enterLoop (e : Boundary c p s) {m : Machine} (h : Ready c p s t 15 m) (st : Saved c p s m) :
    ∃ u, Segment c.base c.caller t (enter c) u ∧ Ready c p s u 18 m ∧
      u.regs.get? .x11 = some c.request ∧ u.regs.get? .x12 = some c.q.start ∧
      u.regs.get? .x14 = some (word c.q.rows.length) := by
  obtain ⟨l15,sp,mem⟩ := h
  let m15 := t
  have ptr15 : m15.regs.get? .x2 = some c.frame := by
    exact sp
  have ok15 : c.readable (c.frame+16) 8  := ⟨rfl,.inl (ok16 c)⟩
  have read15 : loadWord p m15 (c.frame+16) = c.request := by
    rw [sameRead p mem]; exact st.request
  let m16 := advanceRegister c.base 15 m15 .x11 (c.request)
  obtain ⟨h15,l16⟩ := l15.load (j:=16) (ptr:=c.frame) (a:=c.frame+16) (word:=c.request) e
    (.Regidx 2) (.Regidx 11) 16 .x11 id rfl ok15 (alignRead e ok15) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr15))
    read15 put11 rfl (by decide) rfl
  have r15 : Recorded c (event c.base 15 (some (c.frame+16,8))) m15 m16 := by
    apply h15.recorded
    change event c.base 15 ((m15.regs.get? .x2).map (fun y => (y + (16#64),8))) = _
    rw [ptr15]; rfl
  have hreq : m16.regs.get? .x11 = some c.request := advance_known _ _ _ _ _ (by decide)
  have ptr16 : m16.regs.get? .x11 = some c.request := by
    simp (disch := decide) only [m16,advance_other,advance_known,store_other,sp,hreq]
  have ok16 : c.readable (c.request+8) 8  := ⟨rfl,.inr (.inr (.inl rfl))⟩
  have read16 : loadWord p m16 (c.request+8) = word c.q.rows.length := by
    have eq : m16.mem = m.mem := mem; rw [sameRead p eq]; exact (protectRead e st.delta 8 (by decide)).trans e.header.2.1
  let m17 := advanceRegister c.base 16 m16 .x14 (word c.q.rows.length)
  obtain ⟨h16,l17⟩ := l16.load (j:=17) (ptr:=c.request) (a:=c.request+8) (word:=word c.q.rows.length) e
    (.Regidx 11) (.Regidx 14) 8 .x14 id rfl ok16 (alignRead e ok16) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr16))
    read16 put14 rfl (by decide) rfl
  have r16 : Recorded c (event c.base 16 (some (c.request+8,8))) m16 m17 := by
    apply h16.recorded
    change event c.base 16 ((m16.regs.get? .x11).map (fun y => (y + (8#64),8))) = _
    rw [ptr16]; rfl
  have ptr17 : m17.regs.get? .x11 = some c.request := by
    simp (disch := decide) only [m17,m16,advance_other,advance_known,store_other,sp,hreq]
  have ok17 : c.readable (c.request) 8  := ⟨rfl,.inr (.inl rfl)⟩
  have read17 : loadWord p m17 (c.request) = c.q.start := by
    have eq : m17.mem = m.mem := mem
    rw [sameRead p eq]
    have hh := protectRead e st.delta 0 (by decide)
    simp [word] at hh
    exact hh.trans e.header.1
  let m18 := advanceRegister c.base 17 m17 .x12 (c.q.start)
  obtain ⟨h17,l18⟩ := l17.load (j:=18) (ptr:=c.request) (a:=c.request) (word:=c.q.start) e
    (.Regidx 11) (.Regidx 12) 0 .x12 id rfl ok17 (alignRead e ok17) (BitVec.add_zero _)
    (reg11 _ _ ((prepare_read (by decide)).trans ptr17))
    read17 put12 rfl (by decide) rfl
  have r17 : Recorded c (event c.base 17 (some (c.request,8))) m17 m18 := by
    apply h17.recorded
    change event c.base 17 ((m17.regs.get? .x11).map (fun y => (y + (0#64),8))) = _
    rw [ptr17]; simp
  refine ⟨_,r15 (r16 (r17 (.done _))),⟨l18,?_,mem⟩,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m18,m17,m16,m15,advance_known,advance_other,sp]

end Libp2p.GossipOutReady.RISCV64
