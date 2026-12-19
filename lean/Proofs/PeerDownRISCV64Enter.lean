import Proofs.HeapFreeRISCV64Equal
import Proofs.PeerDownRISCV64View
import Proofs.PeerDownRISCV64Branch
import Proofs.PeerDownRISCV64Begin
noncomputable section
namespace Libp2p.PeerDown.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 put28)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

theorem sameRead (p : Mapping) (eq : t.mem = u.mem) : loadWord p t = loadWord p u :=
  HeapFree.RISCV64.sameRead p eq

theorem localInput (e : Boundary c p s) {x : Word} (w : c.localWord x)
    (v : Word) : loadWord p (storeWord p t x v) (c.a.request+40) = loadWord p t (c.a.request+40) := by
  have ne : c.a.request+40 ≠ x := by
    intro eq
    have h := e.inFrame x w 0 (by decide)
    apply (e.independent _ (.inl h)).2.1
    exact ⟨40,by decide,by rw [← eq];simp [address]⟩
  rw [loadStore e (.inl w) ⟨rfl,.inr (.inr (.inr rfl))⟩,writeView,if_neg ne]

structure Entered (c : Call) (p : Mapping) (s t : Machine) : Prop where
  stable : Stable p s t
  pc : t.regs.get? .PC = some (c.base-38896)
  ra : t.regs.get? .x1 = some (c.base+36)
  sp : t.regs.get? .x2 = some c.frame
  state : t.regs.get? .x10 = some c.a.state
  req : t.regs.get? .x11 = some c.a.request
  ctl : controls t = controls s
  initialized : ScoreInvalid.RISCV64.Initialized t

def spills (c : Call) (p : Mapping) (s : Machine) := (storeWord p (storeWord p (storeWord p (storeWord p (saved c p s) (c.frame+48) c.a.state) (c.frame+56) c.a.request) (c.frame+64) c.a.actions) (c.frame+72) c.a.peer)

theorem enter (e : Boundary c p s) :
    ∃ u, Segment c.base c.caller s (lead c) u ∧ Entered c p s u ∧
      u.mem = (spills c p s).mem := by
  obtain ⟨t,init,⟨l2,sp,mem,ctl⟩,state,req,acts,ready⟩ := beginCall e
  let m2 := t
  have p2_2 : m2.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m2,advance_known,advance_other,store_other,redirected,proceeded,sp,state,req,acts]
  have p2_10 : m2.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m2,advance_known,advance_other,store_other,redirected,proceeded,sp,state,req,acts]
  have ok2 : c.writable (c.frame+48) := (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
  let m3 := storeAdvanced p c.base 2 m2 (c.frame+48) (c.a.state)
  obtain ⟨h2,l3⟩ := l2.store (j:=3) (ptr:=c.frame) (a:=c.frame+48) (word:=c.a.state) e
    (.Regidx 10) (.Regidx 2) 48 rfl ok2 (alignWrite e ok2) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p2_2)) (reg10 _ _ ((prepare_read (by decide)).trans p2_10)) rfl
  have r2 : Recorded c (event c.base 2 (some (c.frame+48,8))) m2 m3 := by
    apply h2.recorded
    change event c.base 2 ((m2.regs.get? .x2).map fun a => (a+48#64,8)) = _
    rw [p2_2]; rfl
  have p3_2 : m3.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,state,req,acts]
  have p3_11 : m3.regs.get? .x11 = some (c.a.request) := by
    simp (disch := decide) only [m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,state,req,acts]
  have ok3 : c.writable (c.frame+56) := (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
  let m4 := storeAdvanced p c.base 3 m3 (c.frame+56) (c.a.request)
  obtain ⟨h3,l4⟩ := l3.store (j:=4) (ptr:=c.frame) (a:=c.frame+56) (word:=c.a.request) e
    (.Regidx 11) (.Regidx 2) 56 rfl ok3 (alignWrite e ok3) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p3_2)) (reg11 _ _ ((prepare_read (by decide)).trans p3_11)) rfl
  have r3 : Recorded c (event c.base 3 (some (c.frame+56,8))) m3 m4 := by
    apply h3.recorded
    change event c.base 3 ((m3.regs.get? .x2).map fun a => (a+56#64,8)) = _
    rw [p3_2]; rfl
  have p4_2 : m4.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,state,req,acts]
  have p4_12 : m4.regs.get? .x12 = some (c.a.actions) := by
    simp (disch := decide) only [m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,state,req,acts]
  have ok4 : c.writable (c.frame+64) := (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))
  let m5 := storeAdvanced p c.base 4 m4 (c.frame+64) (c.a.actions)
  obtain ⟨h4,l5⟩ := l4.store (j:=5) (ptr:=c.frame) (a:=c.frame+64) (word:=c.a.actions) e
    (.Regidx 12) (.Regidx 2) 64 rfl ok4 (alignWrite e ok4) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p4_2)) (reg12 _ _ ((prepare_read (by decide)).trans p4_12)) rfl
  have r4 : Recorded c (event c.base 4 (some (c.frame+64,8))) m4 m5 := by
    apply h4.recorded
    change event c.base 4 ((m4.regs.get? .x2).map fun a => (a+64#64,8)) = _
    rw [p4_2]; rfl
  have p5_11 : m5.regs.get? .x11 = some (c.a.request) := by
    simp (disch := decide) only [m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,state,req,acts]
  have ok5 : c.readable (c.a.request+40) 8 := ⟨rfl,.inr (.inr (.inr rfl))⟩
  have value5 : loadWord p m5 (c.a.request+40) = word c.a.q.peerOffset := by
    change loadWord p (storeWord p (storeWord p (storeWord p t (c.frame+48) c.a.state)
        (c.frame+56) c.a.request) (c.frame+64) c.a.actions) _ = _
    rw [localInput e (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))),localInput e (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))),localInput e (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))),sameRead p mem,saved,localInput e (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))]
    exact e.inputs.offset
  let m6 := advanceRegister c.base 5 m5 .x5 (word c.a.q.peerOffset)
  obtain ⟨h5,l6⟩ := l5.load (j:=6) (ptr:=c.a.request) (a:=c.a.request+40) (word:=word c.a.q.peerOffset) e
    (.Regidx 11) (.Regidx 5) 40 .x5 id rfl ok5 (e.aligned _ ok5) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p5_11)) value5 put5 rfl (by decide) rfl
  have r5 : Recorded c (event c.base 5 (some (c.a.request+40,8))) m5 m6 := by
    apply h5.recorded
    change event c.base 5 ((m5.regs.get? .x11).map fun a => (a+40#64,8)) = _
    rw [p5_11]; rfl
  have p6_10 : m6.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,state,req,acts]
  have p6_5 : m6.regs.get? .x5 = some (word c.a.q.peerOffset) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,state,req,acts]
  have ex6 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 6 m6) _ (.Regidx 10) (.Regidx 5) (.Regidx 5) .ADD (c.a.state) (word c.a.q.peerOffset)
    (reg10 _ _ ((prepare_read (by decide)).trans p6_10)) (reg5 _ _ ((prepare_read (by decide)).trans p6_5)) (put5 _ _)
  let m7 := advanceRegister c.base 6 m6 .x5 (c.a.peer)
  obtain ⟨h6,l7⟩ := l6.writeReg (j:=7) e .x5 (c.a.peer) rfl (by decide) rfl ex6
  have r6 : Recorded c (event c.base 6) m6 m7 := h6.recorded rfl
  have p7_2 : m7.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,state,req,acts]
  have p7_5 : m7.regs.get? .x5 = some (c.a.peer) := by
    simp (disch := decide) only [m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,state,req,acts]
  have ok7 : c.writable (c.frame+72) := (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))
  let m8 := storeAdvanced p c.base 7 m7 (c.frame+72) (c.a.peer)
  obtain ⟨h7,l8⟩ := l7.store (j:=8) (ptr:=c.frame) (a:=c.frame+72) (word:=c.a.peer) e
    (.Regidx 5) (.Regidx 2) 72 rfl ok7 (alignWrite e ok7) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p7_2)) (reg5 _ _ ((prepare_read (by decide)).trans p7_5)) rfl
  have r7 : Recorded c (event c.base 7 (some (c.frame+72,8))) m7 m8 := by
    apply h7.recorded
    change event c.base 7 ((m7.regs.get? .x2).map fun a => (a+72#64,8)) = _
    rw [p7_2]; rfl
  obtain ⟨jump,stable⟩ := transferGossip e l8
  have r8 : Recorded c (event c.base 8) m8 (enterGossip c.base m8) := jump.recorded rfl
  have ready8 : ScoreInvalid.RISCV64.Initialized m8 :=
    keepStore (keepAdvance (keepAdvance (keepStore (keepStore (keepStore ready)))))
  have ready9 : ScoreInvalid.RISCV64.Initialized (enterGossip c.base m8) :=
    (((ready8.afterPut _ _).afterPut _ _).afterPut _ _).afterPut _ _
  refine ⟨_,init.append (r2 (r3 (r4 (r5 (r6 (r7 (r8 (.done _)))))))),⟨stable,read_put _ _ _,?_,?_,?_,?_,?_,ready9⟩,?_⟩
  · rw [enterGossip,read_put_other _ _ _ _ (by decide),read_put,linkGossip]
  · simp (disch := decide) only [enterGossip_other,m8,m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp]
  · simp (disch := decide) only [enterGossip_other,m8,m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,state]
  · simp (disch := decide) only [enterGossip_other,m8,m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,req]
  · rw [← ctl]; simp (disch := decide) only [controls,enterGossip_other,m8,m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp]
  · change (storeWord p (storeWord p (storeWord p (storeWord p t (c.frame+48) c.a.state) (c.frame+56) c.a.request) (c.frame+64) c.a.actions) (c.frame+72) c.a.peer).mem = _
    unfold spills storeWord
    repeat apply VarintLength.RISCV64.patchWord_mem_congr
    exact mem

end Libp2p.PeerDown.RISCV64
