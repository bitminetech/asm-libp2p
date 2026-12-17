import Proofs.ShellSizeRISCV64Steps
import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.CtlIdontwantRISCV64Flow
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps

noncomputable section
namespace Libp2p.CtlIdontwant.RISCV64
open PbNext (Word word Byte source byteAt Fits Valid Stage Block Label Step Path Response empty invalid scalarResult addByte)
open PbNext (wideZero wideLow nextIndex nextShift nextByte)
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30 reg31 put31)
set_option maxRecDepth 100000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

variable {i j : Fin 120}

variable {m : Machine} {o : Response} {left head : Word}
open VarintLength.RISCV64 (patchByte)
theorem stamp {h0 : Word} (bound : h0 < c.q.slots) (e : Boundary c p s)
    (h : Copying c p s t m 102 o.next o.value o.length (entry c.ring h0))
    (z : Ready (storage c p s) c.q m left head) :
    ∃ u, Segment c.base c.caller t (phase c stampPath 0 (entry c.ring h0)) u ∧ Copying c p s u (storeWord p (storeWord p m (entry c.ring h0) c.q.heartbeat) ((entry c.ring h0)+8) o.length) 106 o.next o.value o.length ((entry c.ring h0)+16) := by
  obtain ⟨⟨l0,mem,old10,old11,old12,old13,old14,old15⟩,old28⟩ := h
  have v11at0 : t.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old28]
  have ok0 : c.readable (c.actions+40) 8 := .inl ⟨rfl,5,by decide,rfl⟩
  have mem0 : t.mem = m.mem := mem
  let m1 := advanceRegister c.base 102 t .x16 (c.q.heartbeat)
  obtain ⟨edge0,l1⟩ := l0.load (j:=103) (ptr:=c.actions) (a:=c.actions+40) (word:=c.q.heartbeat) e
    (.Regidx 11) (.Regidx 16) 40 .x16 (fun w => w) rfl ok0 (alignRead e ok0) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans v11at0)) ((congrFun (sameRead p mem0) (c.actions+40)).trans z.clock) put16 rfl (by decide) rfl
  have obs0 : Recorded c (event c.base 102 (some (c.actions+40,8))) t m1 := by
    apply edge0.recorded
    change event c.base 102 ((t.regs.get? .x11).map (fun y => (y + (40#64),8))) = _
    rw [v11at0]; rfl
  have v28at1 : m1.regs.get? .x28 = some (entry c.ring h0) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old28]
  have v16at1 : m1.regs.get? .x16 = some (c.q.heartbeat) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old28]
  have ok1 : c.writable ((entry c.ring h0)) := .inr (.inr (.inr ⟨h0,bound,.inl rfl⟩))
  let m2 := storeAdvanced p c.base 103 m1 ((entry c.ring h0)) (c.q.heartbeat)
  obtain ⟨edge1,l2⟩ := l1.store (j:=104) (word:=c.q.heartbeat) (ptr:=entry c.ring h0) (a:=(entry c.ring h0)) e
    (.Regidx 16) (.Regidx 28) 0 rfl ok1 (alignWrite e ok1) (BitVec.add_zero _)
    (reg28 _ _ ((prepare_read (by decide)).trans v28at1)) (reg16 _ _ ((prepare_read (by decide)).trans v16at1)) rfl
  have store1 : m1.mem = m.mem := mem
  have obs1 : Recorded c (event c.base 103 (some ((entry c.ring h0),8))) m1 m2 := by
    apply edge1.recorded
    change event c.base 103 ((m1.regs.get? .x28).map (fun y => (y + (0#64),8))) = _
    rw [v28at1]; simp
  have v28at2 : m2.regs.get? .x28 = some (entry c.ring h0) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old28]
  have v15at2 : m2.regs.get? .x15 = some (o.length) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old28]
  have ok2 : c.writable ((entry c.ring h0)+8) := .inr (.inr (.inr ⟨h0,bound,.inr rfl⟩))
  let m3 := storeAdvanced p c.base 104 m2 ((entry c.ring h0)+8) (o.length)
  obtain ⟨edge2,l3⟩ := l2.store (j:=105) (word:=o.length) (ptr:=entry c.ring h0) (a:=(entry c.ring h0)+8) e
    (.Regidx 15) (.Regidx 28) 8 rfl ok2 (alignWrite e ok2) rfl
    (reg28 _ _ ((prepare_read (by decide)).trans v28at2)) (reg15 _ _ ((prepare_read (by decide)).trans v15at2)) rfl
  have store2 : m2.mem = (storeWord p m ((entry c.ring h0)) (c.q.heartbeat)).mem := storeEq store1 ((entry c.ring h0)) (c.q.heartbeat) p
  have obs2 : Recorded c (event c.base 104 (some ((entry c.ring h0)+8,8))) m2 m3 := by
    apply edge2.recorded
    change event c.base 104 ((m2.regs.get? .x28).map (fun y => (y + (8#64),8))) = _
    rw [v28at2]; rfl
  have v28at3 : m3.regs.get? .x28 = some (entry c.ring h0) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old28]
  have ex3 := Observed.RISCV64.execute_addi (prepared c.base 105 m3) _ (.Regidx 28) (.Regidx 28) 16 _
    (reg28 _ _ ((prepare_read (by decide)).trans v28at3)) (put28 _ _)
  let m4 := advanceRegister c.base 105 m3 .x28 ((entry c.ring h0) + 16#64)
  obtain ⟨edge3,l4⟩ := l3.writeReg (j:=106) e .x28 ((entry c.ring h0) + 16#64) rfl (by decide) rfl ex3
  refine ⟨m4,?_,?_⟩
  · exact obs0 (obs1 (obs2 (edge3.recorded rfl (.done _))))
  refine ⟨⟨l4,?_, ?_,?_,?_, ?_,?_,?_⟩,?_⟩
  · exact storeEq store2 ((entry c.ring h0)+8) (o.length) p
  all_goals simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old28,atStage,BitVec.add_zero,BitVec.zero_add,source,CtlIdontwant.entry]
  all_goals simp [word,BitVec.add_assoc]


end Libp2p.CtlIdontwant.RISCV64
