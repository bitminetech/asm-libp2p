import Models.GossipPeerDownRISCV64Trace
import Proofs.GossipPeerDownView
import Proofs.GossipPeerDownRISCV64Recorded
noncomputable section
namespace Libp2p.GossipPeerDown.RISCV64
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

theorem canRead {x : Address} (ok : c.writable x) : c.readable x 8 := by
  refine ⟨rfl,?_⟩
  rcases ok with h|h
  · exact .inl h
  · exact .inr (.inl (changeData h))

theorem alignWrite (e : Boundary c p s) {x : Address} (ok : c.writable x) : x.toNat % 8 = 0 :=
  e.aligned _ (canRead ok)

theorem layout (i : Fin 59) : (siteAt i).offset = i.val*4 := by
  revert i; decide +kernel

variable {i : Fin 59}
structure At (c : Call) (p : Mapping) (s t : Machine) (i : Fin 59) (m : Machine) (f : Controls) : Prop where
  live : Live c p s t i
  sp : t.regs.get? .x2 = some c.frame
  mem : t.mem = m.mem
  ctl : controls t = f

def saved (c : Call) (p : Mapping) (s : Machine) := storeWord p s (c.frame+56) c.caller

theorem beginCall (e : Boundary c p s) :
    ∃ u, Segment c.base c.caller s (prologue c) u ∧ At c p s u 2 (saved c p s) (controls s) ∧
      u.regs.get? .x10 = some c.a.state ∧ u.regs.get? .x11 = some c.a.request := by
  have entry : s.regs.get? .PC = some (sitePC c.base 0) := by
    rw [sitePC,layout];simpa using e.pc
  have l : Live c p s s 0 := ⟨Stable.refl p s,e.image,entry⟩
  have input : (prepared c.base 0 s).regs.get? .x2 = some c.stack :=
    (prepare_read (by decide : Register.x2 ≠ .nextPC)).trans e.stackPtr
  have ex := execute_stack_adjust (prepared c.base 0 s) c.stack (-64#12) input
  have adjust : c.stack + (-64#12).signExtend 64 = c.frame := by
    rw [Call.frame,BitVec.sub_eq_add_neg];rfl
  rw [adjust] at ex
  let m := advanceRegister c.base 0 s .x2 c.frame
  obtain ⟨h,l1⟩ := l.writeReg (j:=1) e .x2 c.frame rfl (by decide) rfl ex
  have r : Recorded c (event c.base 0) s m := h.recorded rfl
  have sp : m.regs.get? .x2 = some c.frame := advance_known _ _ _ _ _ (by decide)
  have link : m.regs.get? .x1 = some c.caller := by
    simp (disch := decide) only [m,advance_other,e.returnPtr]
  have ok : c.writable (c.frame+56) := (.inl (.inr (.inr (.inr (.inr (.inr rfl))))))
  let u := storeAdvanced p c.base 1 m (c.frame+56) c.caller
  obtain ⟨h1,l2⟩ := l1.store (j:=2) (word:=c.caller) (ptr:=c.frame) (a:=c.frame+56) e
    (.Regidx 1) (.Regidx 2) 56 rfl ok (alignWrite e ok) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans sp)) (read_x1 _ _ ((prepare_read (by decide)).trans link)) rfl
  have r1 : Recorded c (event c.base 1 (some (c.frame+56,8))) m u := by
    apply h1.recorded
    change event c.base 1 ((m.regs.get? .x2).map fun a => (a+56#64,8)) = _
    rw [sp];rfl
  refine ⟨u,r (r1 (.done _)),⟨l2,?_,rfl,?_⟩,?_,?_⟩
  all_goals simp (disch := decide) only [controls,u,m,advance_known,advance_other,store_other,
    e.statePtr,e.requestPtr]

def dropPC (b : Address) := b-3184
def enterDrop (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 14 s) .nextPC (dropPC base)) .x1
    (sequentialTarget base 14)) .PC (dropPC base)

theorem transferDrop (e : Boundary c p s) (l : Live c p s t 14) :
    Edge c 14 t (enterDrop c.base t) ∧ Stable p s (enterDrop c.base t) := by
  have prep : Stable p s (prepared c.base 14 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 14 t).regs.get? .PC = some (sitePC c.base 14) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 14 + (2093912#21).signExtend 64 = dropPC c.base := by
    change c.base + 56#64 + (2093912#21).signExtend 64 = c.base -3184
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 14 + (2093912#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (2^64-3184) (by decide)
    unfold dropPC; rw [BitVec.sub_eq_add_neg]; exact z
  have ex := execute_call (prepared c.base 14 t) (sitePC c.base 14) (sequentialTarget c.base 14)
    (2093912#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkDrop (b : Address) : sequentialTarget b 14 = b+60 := by
  change b + 56#64 + 4#64 = b + 60#64
  rw [BitVec.add_assoc]; rfl

theorem enterDrop_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterDrop b s).regs.get? r = s.regs.get? r := by
  rw [enterDrop,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def meshPC (b : Address) := b+5760
def enterMesh (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 26 s) .nextPC (meshPC base)) .x1
    (sequentialTarget base 26)) .PC (meshPC base)

theorem transferMesh (e : Boundary c p s) (l : Live c p s t 26) :
    Edge c 26 t (enterMesh c.base t) ∧ Stable p s (enterMesh c.base t) := by
  have prep : Stable p s (prepared c.base 26 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 26 t).regs.get? .PC = some (sitePC c.base 26) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 26 + (5656#21).signExtend 64 = meshPC c.base := by
    change c.base + 104#64 + (5656#21).signExtend 64 = c.base +5760
    rw [BitVec.add_assoc]; rfl
  have even : Sail.BitVec.access (sitePC c.base 26 + (5656#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even 5760 (by decide)
    exact z
  have ex := execute_call (prepared c.base 26 t) (sitePC c.base 26) (sequentialTarget c.base 26)
    (5656#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkMesh (b : Address) : sequentialTarget b 26 = b+108 := by
  change b + 104#64 + 4#64 = b + 108#64
  rw [BitVec.add_assoc]; rfl

theorem enterMesh_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterMesh b s).regs.get? r = s.regs.get? r := by
  rw [enterMesh,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

end Libp2p.GossipPeerDown.RISCV64
