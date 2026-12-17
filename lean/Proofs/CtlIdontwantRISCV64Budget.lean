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

private theorem minusOne (x : Word) :
    x + sign_extend (m:=64) (4095#12) = x-1 := by
  rw [BitVec.sub_eq_add_neg]
  rfl

theorem spendBudget (e : Boundary c p s)
    (h : Pending c p s t m 87 o.next o.value o.length)
    (z : Ready (storage c p s) c.q m left head) :
    ∃ u, Segment c.base c.caller t (phase c spendPath) u ∧ Pending c p s u (storeWord p m (c.actions+32) (left-1)) 90 o.next o.value o.length := by
  obtain ⟨l0,mem,old10,old11,old12,old13,old14,old15⟩ := h
  have v11at0 : t.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  have ok0 : c.readable (c.actions+32) 8 := .inl ⟨rfl,4,by decide,rfl⟩
  have mem0 : t.mem = m.mem := mem
  let m1 := advanceRegister c.base 87 t .x16 (left)
  obtain ⟨edge0,l1⟩ := l0.load (j:=88) (ptr:=c.actions) (a:=c.actions+32) (word:=left) e
    (.Regidx 11) (.Regidx 16) 32 .x16 (fun w => w) rfl ok0 (alignRead e ok0) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans v11at0)) ((congrFun (sameRead p mem0) (c.actions+32)).trans z.budget) put16 rfl (by decide) rfl
  have obs0 : Recorded c (event c.base 87 (some (c.actions+32,8))) t m1 := by
    apply edge0.recorded
    change event c.base 87 ((t.regs.get? .x11).map (fun y => (y + (32#64),8))) = _
    rw [v11at0]; rfl
  have v16at1 : m1.regs.get? .x16 = some (left) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  have ex1 := Observed.RISCV64.execute_addi (prepared c.base 88 m1) _ (.Regidx 16) (.Regidx 16) 4095 _
    (reg16 _ _ ((prepare_read (by decide)).trans v16at1)) (put16 _ _)
  erw [minusOne] at ex1
  let m2 := advanceRegister c.base 88 m1 .x16 ((left) - 1)
  obtain ⟨edge1,l2⟩ := l1.writeReg (j:=89) e .x16 ((left) - 1) rfl (by decide) rfl ex1
  have v11at2 : m2.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  have v16at2 : m2.regs.get? .x16 = some ((left) - 1) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  have ok2 : c.writable ((c.actions)+32) := .inl rfl
  let m3 := storeAdvanced p c.base 89 m2 ((c.actions)+32) ((left) - 1)
  obtain ⟨edge2,l3⟩ := l2.store (j:=90) (word:=(left) - 1) (ptr:=c.actions) (a:=(c.actions)+32) e
    (.Regidx 16) (.Regidx 11) 32 rfl ok2 (alignWrite e ok2) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans v11at2)) (reg16 _ _ ((prepare_read (by decide)).trans v16at2)) rfl
  have store2 : m2.mem = m.mem := mem
  have obs2 : Recorded c (event c.base 89 (some ((c.actions)+32,8))) m2 m3 := by
    apply edge2.recorded
    change event c.base 89 ((m2.regs.get? .x11).map (fun y => (y + (32#64),8))) = _
    rw [v11at2]; rfl
  refine ⟨m3,?_,?_⟩
  · exact obs0 (edge1.recorded rfl (obs2 (.done _)))
  refine ⟨l3,?_, ?_,?_,?_, ?_,?_,?_⟩
  · exact storeEq store2 ((c.actions)+32) ((left) - 1) p
  all_goals simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,atStage,BitVec.add_zero,BitVec.zero_add,source,CtlIdontwant.entry]
  all_goals simp [word,BitVec.add_assoc]

theorem restartScan (e : Boundary c p s)
    (h : Waiting c p s t m 115 o.next)
    (z : Ready (storage c p s) c.q m left head) :
    ∃ u, Segment c.base c.caller t (phase c reloadPath) u ∧ Inv c.ring m c p s u o.next.toNat (.scan 0 0 0) := by
  obtain ⟨l0,mem,old10,old11,old12,old13⟩ := h
  have v11at0 : t.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13]
  have ok0 : c.readable (c.actions+8) 8 := .inl ⟨rfl,1,by decide,rfl⟩
  have mem0 : t.mem = m.mem := mem
  let m1 := advanceRegister c.base 115 t .x28 (word c.q.input.length)
  obtain ⟨edge0,l1⟩ := l0.load (j:=116) (ptr:=c.actions) (a:=c.actions+8) (word:=word c.q.input.length) e
    (.Regidx 11) (.Regidx 28) 8 .x28 (fun w => w) rfl ok0 (alignRead e ok0) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans v11at0)) ((congrFun (sameRead p mem0) (c.actions+8)).trans z.size) put28 rfl (by decide) rfl
  have obs0 : Recorded c (event c.base 115 (some (c.actions+8,8))) t m1 := by
    apply edge0.recorded
    change event c.base 115 ((t.regs.get? .x11).map (fun y => (y + (8#64),8))) = _
    rw [v11at0]; rfl
  have ex1 := Observed.RISCV64.execute_addi (prepared c.base 116 m1) _ (.Regidx 0) (.Regidx 29) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 116 m1) = .ok 0#64 _ from rfl) (put29 _ _)
  rw [BitVec.zero_add] at ex1
  let m2 := advanceRegister c.base 116 m1 .x29 (0#64)
  obtain ⟨edge1,l2⟩ := l1.writeReg (j:=117) e .x29 (0#64) rfl (by decide) rfl ex1
  let m3 := redirect c.base 117 15 m2
  obtain ⟨edge2,l3⟩ := l2.taken (j:=15) e (jump117 e l2)
  have ex3 := Observed.RISCV64.execute_addi (prepared c.base 15 m3) _ (.Regidx 0) (.Regidx 14) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 15 m3) = .ok 0#64 _ from rfl) (put14 _ _)
  rw [BitVec.zero_add] at ex3
  let m4 := advanceRegister c.base 15 m3 .x14 (0#64)
  obtain ⟨edge3,l4⟩ := l3.writeReg (j:=16) e .x14 (0#64) rfl (by decide) rfl ex3
  have ex4 := Observed.RISCV64.execute_addi (prepared c.base 16 m4) _ (.Regidx 0) (.Regidx 15) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 16 m4) = .ok 0#64 _ from rfl) (put15 _ _)
  rw [BitVec.zero_add] at ex4
  let m5 := advanceRegister c.base 16 m4 .x15 (0#64)
  obtain ⟨edge4,l5⟩ := l4.writeReg (j:=17) e .x15 (0#64) rfl (by decide) rfl ex4
  refine ⟨m5,?_,?_⟩
  · exact obs0 (edge1.recorded rfl (edge2.recorded rfl (edge3.recorded rfl (edge4.recorded rfl (.done _)))))
  refine ⟨l5,?_, ?_,?_,?_,?_⟩
  · exact mem
  all_goals simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,atStage,BitVec.add_zero,BitVec.zero_add,source,CtlIdontwant.entry]
  all_goals simp [word,BitVec.add_assoc]


end Libp2p.CtlIdontwant.RISCV64
