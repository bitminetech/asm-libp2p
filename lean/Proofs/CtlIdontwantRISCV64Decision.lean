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

theorem ifFound {j : Nat} (cond : o.found = 1) (e : Boundary c p s)
    (h : Inv c.ring m c p s t j (.report o))
    (_z : Ready (storage c p s) c.q m left head) :
    ∃ u, Segment c.base c.caller t (phase c absentPath) u ∧ Notice c p s u m o := by
  have l0 : Live c p s t 83 := h.live
  have mem := h.mem
  obtain ⟨old28,old29,old14,old15,old13⟩ := h.regs
  have ex0 := Observed.RISCV64.execute_addi (prepared c.base 83 t) _ (.Regidx 0) (.Regidx 5) 1 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 83 t) = .ok 0#64 _ from rfl) (put5 _ _)
  rw [BitVec.zero_add] at ex0
  let m1 := advanceRegister c.base 83 t .x5 (1#64)
  obtain ⟨edge0,l1⟩ := l0.writeReg (j:=84) e .x5 (1#64) rfl (by decide) rfl ex0
  have v28at1 : m1.regs.get? .x28 = some (o.found) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,h.src,h.io,h.lastVal,old28,old29,old14,old15,old13]
  have v5at1 : m1.regs.get? .x5 = some (1#64) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,h.src,h.io,h.lastVal,old28,old29,old14,old15,old13]
  have ex1 := branch84 e l1 v28at1 v5at1
  have dec1 : ¬((o.found) ≠ (1#64)) := by exact fun hn => hn cond
  dsimp only at ex1
  rw [if_neg dec1] at ex1
  let m2 := proceed c.base 84 m1
  obtain ⟨edge1,l2⟩ := l1.fall (j:=85) e rfl ex1
  refine ⟨m2,?_,?_⟩
  · exact edge0.recorded rfl (edge1.recorded rfl (.done _))
  refine ⟨⟨l2,?_, ?_,?_,?_, ?_,?_,?_⟩,?_⟩
  · exact mem
  all_goals simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,h.src,h.io,h.lastVal,old28,old29,old14,old15,old13,atStage,BitVec.add_zero,BitVec.zero_add,source,CtlIdontwant.entry]
  all_goals simp [word,BitVec.add_assoc]

theorem ifNotFound {j : Nat} (cond : ¬(o.found = 1)) (e : Boundary c p s)
    (h : Inv c.ring m c p s t j (.report o))
    (_z : Ready (storage c p s) c.q m left head) :
    ∃ u, Segment c.base c.caller t (phase c absentPath) u ∧ ExitAt c p s u m := by
  have l0 : Live c p s t 83 := h.live
  have mem := h.mem
  obtain ⟨old28,old29,old14,old15,old13⟩ := h.regs
  have ex0 := Observed.RISCV64.execute_addi (prepared c.base 83 t) _ (.Regidx 0) (.Regidx 5) 1 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 83 t) = .ok 0#64 _ from rfl) (put5 _ _)
  rw [BitVec.zero_add] at ex0
  let m1 := advanceRegister c.base 83 t .x5 (1#64)
  obtain ⟨edge0,l1⟩ := l0.writeReg (j:=84) e .x5 (1#64) rfl (by decide) rfl ex0
  have v28at1 : m1.regs.get? .x28 = some (o.found) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,h.src,h.io,h.lastVal,old28,old29,old14,old15,old13]
  have v5at1 : m1.regs.get? .x5 = some (1#64) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,h.src,h.io,h.lastVal,old28,old29,old14,old15,old13]
  have ex1 := branch84 e l1 v28at1 v5at1
  have dec1 : (o.found) ≠ (1#64) := by exact cond
  dsimp only at ex1
  rw [if_pos dec1] at ex1
  let m2 := redirect c.base 84 118 m1
  obtain ⟨edge1,l2⟩ := l1.taken (j:=118) e ex1
  refine ⟨m2,?_,?_⟩
  · exact edge0.recorded rfl (edge1.recorded rfl (.done _))
  refine ⟨l2,?_⟩
  · exact mem

theorem ifSelected (cond : o.key = 10) (e : Boundary c p s)
    (h : Notice c p s t m o)
    (_z : Ready (storage c p s) c.q m left head) :
    ∃ u, Segment c.base c.caller t (phase c pickPath) u ∧ Pending c p s u m 87 o.next o.value o.length := by
  obtain ⟨⟨l0,mem,old10,old11,old12,old13,old14,old15⟩,old29⟩ := h
  have ex0 := Observed.RISCV64.execute_addi (prepared c.base 85 t) _ (.Regidx 0) (.Regidx 5) 10 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 85 t) = .ok 0#64 _ from rfl) (put5 _ _)
  rw [BitVec.zero_add] at ex0
  let m1 := advanceRegister c.base 85 t .x5 (10#64)
  obtain ⟨edge0,l1⟩ := l0.writeReg (j:=86) e .x5 (10#64) rfl (by decide) rfl ex0
  have v29at1 : m1.regs.get? .x29 = some (o.key) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old29]
  have v5at1 : m1.regs.get? .x5 = some (10#64) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old29]
  have ex1 := branch86 e l1 v29at1 v5at1
  have dec1 : ¬((o.key) ≠ (10#64)) := by exact fun hn => hn cond
  dsimp only at ex1
  rw [if_neg dec1] at ex1
  let m2 := proceed c.base 86 m1
  obtain ⟨edge1,l2⟩ := l1.fall (j:=87) e rfl ex1
  refine ⟨m2,?_,?_⟩
  · exact edge0.recorded rfl (edge1.recorded rfl (.done _))
  refine ⟨l2,?_, ?_,?_,?_, ?_,?_,?_⟩
  · exact mem
  all_goals simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old29,atStage,BitVec.add_zero,BitVec.zero_add,source,CtlIdontwant.entry]
  all_goals simp [word,BitVec.add_assoc]

theorem ifNotSelected (cond : ¬(o.key = 10)) (e : Boundary c p s)
    (h : Notice c p s t m o)
    (_z : Ready (storage c p s) c.q m left head) :
    ∃ u, Segment c.base c.caller t (phase c pickPath) u ∧ Waiting c p s u m 115 o.next := by
  obtain ⟨⟨l0,mem,old10,old11,old12,old13,old14,old15⟩,old29⟩ := h
  have ex0 := Observed.RISCV64.execute_addi (prepared c.base 85 t) _ (.Regidx 0) (.Regidx 5) 10 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 85 t) = .ok 0#64 _ from rfl) (put5 _ _)
  rw [BitVec.zero_add] at ex0
  let m1 := advanceRegister c.base 85 t .x5 (10#64)
  obtain ⟨edge0,l1⟩ := l0.writeReg (j:=86) e .x5 (10#64) rfl (by decide) rfl ex0
  have v29at1 : m1.regs.get? .x29 = some (o.key) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old29]
  have v5at1 : m1.regs.get? .x5 = some (10#64) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old29]
  have ex1 := branch86 e l1 v29at1 v5at1
  have dec1 : (o.key) ≠ (10#64) := by exact cond
  dsimp only at ex1
  rw [if_pos dec1] at ex1
  let m2 := redirect c.base 86 115 m1
  obtain ⟨edge1,l2⟩ := l1.taken (j:=115) e ex1
  refine ⟨m2,?_,?_⟩
  · exact edge0.recorded rfl (edge1.recorded rfl (.done _))
  refine ⟨l2,?_, ?_,?_,?_,?_⟩
  · exact mem
  all_goals simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old29,atStage,BitVec.add_zero,BitVec.zero_add,source,CtlIdontwant.entry]
  all_goals simp [word,BitVec.add_assoc]

theorem ifUsable (cond : o.length-1 < 32) (e : Boundary c p s)
    (h : Pending c p s t m 90 o.next o.value o.length)
    (_z : Ready (storage c p s) c.q m left head) :
    ∃ u, Segment c.base c.caller t (phase c sizePath) u ∧ Pending c p s u m 93 o.next o.value o.length := by
  obtain ⟨l0,mem,old10,old11,old12,old13,old14,old15⟩ := h
  have v15at0 : t.regs.get? .x15 = some (o.length) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  have ex0 := Observed.RISCV64.execute_addi (prepared c.base 90 t) _ (.Regidx 15) (.Regidx 16) 4095 _
    (reg15 _ _ ((prepare_read (by decide)).trans v15at0)) (put16 _ _)
  erw [minusOne] at ex0
  let m1 := advanceRegister c.base 90 t .x16 ((o.length) - 1)
  obtain ⟨edge0,l1⟩ := l0.writeReg (j:=91) e .x16 ((o.length) - 1) rfl (by decide) rfl ex0
  have ex1 := Observed.RISCV64.execute_addi (prepared c.base 91 m1) _ (.Regidx 0) (.Regidx 5) 32 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 91 m1) = .ok 0#64 _ from rfl) (put5 _ _)
  rw [BitVec.zero_add] at ex1
  let m2 := advanceRegister c.base 91 m1 .x5 (32#64)
  obtain ⟨edge1,l2⟩ := l1.writeReg (j:=92) e .x5 (32#64) rfl (by decide) rfl ex1
  have v16at2 : m2.regs.get? .x16 = some ((o.length) - 1) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  have v5at2 : m2.regs.get? .x5 = some (32#64) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  have ex2 := branch92 e l2 v16at2 v5at2
  have dec2 : ¬(¬((o.length) - 1) < (32#64)) := by exact fun hn => hn cond
  dsimp only at ex2
  rw [if_neg dec2] at ex2
  let m3 := proceed c.base 92 m2
  obtain ⟨edge2,l3⟩ := l2.fall (j:=93) e rfl ex2
  refine ⟨m3,?_,?_⟩
  · exact edge0.recorded rfl (edge1.recorded rfl (edge2.recorded rfl (.done _)))
  refine ⟨l3,?_, ?_,?_,?_, ?_,?_,?_⟩
  · exact mem
  all_goals simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,atStage,BitVec.add_zero,BitVec.zero_add,source,CtlIdontwant.entry]
  all_goals simp [word,BitVec.add_assoc]

theorem ifNotUsable (cond : ¬(o.length-1 < 32)) (e : Boundary c p s)
    (h : Pending c p s t m 90 o.next o.value o.length)
    (_z : Ready (storage c p s) c.q m left head) :
    ∃ u, Segment c.base c.caller t (phase c sizePath) u ∧ Waiting c p s u m 113 o.next := by
  obtain ⟨l0,mem,old10,old11,old12,old13,old14,old15⟩ := h
  have v15at0 : t.regs.get? .x15 = some (o.length) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  have ex0 := Observed.RISCV64.execute_addi (prepared c.base 90 t) _ (.Regidx 15) (.Regidx 16) 4095 _
    (reg15 _ _ ((prepare_read (by decide)).trans v15at0)) (put16 _ _)
  erw [minusOne] at ex0
  let m1 := advanceRegister c.base 90 t .x16 ((o.length) - 1)
  obtain ⟨edge0,l1⟩ := l0.writeReg (j:=91) e .x16 ((o.length) - 1) rfl (by decide) rfl ex0
  have ex1 := Observed.RISCV64.execute_addi (prepared c.base 91 m1) _ (.Regidx 0) (.Regidx 5) 32 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 91 m1) = .ok 0#64 _ from rfl) (put5 _ _)
  rw [BitVec.zero_add] at ex1
  let m2 := advanceRegister c.base 91 m1 .x5 (32#64)
  obtain ⟨edge1,l2⟩ := l1.writeReg (j:=92) e .x5 (32#64) rfl (by decide) rfl ex1
  have v16at2 : m2.regs.get? .x16 = some ((o.length) - 1) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  have v5at2 : m2.regs.get? .x5 = some (32#64) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  have ex2 := branch92 e l2 v16at2 v5at2
  have dec2 : ¬((o.length) - 1) < (32#64) := by exact cond
  dsimp only at ex2
  rw [if_pos dec2] at ex2
  let m3 := redirect c.base 92 113 m2
  obtain ⟨edge2,l3⟩ := l2.taken (j:=113) e ex2
  refine ⟨m3,?_,?_⟩
  · exact edge0.recorded rfl (edge1.recorded rfl (edge2.recorded rfl (.done _)))
  refine ⟨l3,?_, ?_,?_,?_,?_⟩
  · exact mem
  all_goals simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,atStage,BitVec.add_zero,BitVec.zero_add,source,CtlIdontwant.entry]
  all_goals simp [word,BitVec.add_assoc]

theorem ifExhausted (cond : left = 0) (e : Boundary c p s)
    (h : Waiting c p s t m 113 o.next)
    (z : Ready (storage c p s) c.q m left head) :
    ∃ u, Segment c.base c.caller t (phase c testPath) u ∧ ExitAt c p s u m := by
  obtain ⟨l0,mem,old10,old11,old12,old13⟩ := h
  have v11at0 : t.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13]
  have ok0 : c.readable (c.actions+32) 8 := .inl ⟨rfl,4,by decide,rfl⟩
  have mem0 : t.mem = m.mem := mem
  let m1 := advanceRegister c.base 113 t .x16 (left)
  obtain ⟨edge0,l1⟩ := l0.load (j:=114) (ptr:=c.actions) (a:=c.actions+32) (word:=left) e
    (.Regidx 11) (.Regidx 16) 32 .x16 (fun w => w) rfl ok0 (alignRead e ok0) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans v11at0)) ((congrFun (sameRead p mem0) (c.actions+32)).trans z.budget) put16 rfl (by decide) rfl
  have obs0 : Recorded c (event c.base 113 (some (c.actions+32,8))) t m1 := by
    apply edge0.recorded
    change event c.base 113 ((t.regs.get? .x11).map (fun y => (y + (32#64),8))) = _
    rw [v11at0]; rfl
  have v16at1 : m1.regs.get? .x16 = some (left) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13]
  have ex1 := branch114 e l1 v16at1
  have dec1 : (left) = (0#64) := by exact cond
  dsimp only at ex1
  rw [if_pos dec1] at ex1
  let m2 := redirect c.base 114 118 m1
  obtain ⟨edge1,l2⟩ := l1.taken (j:=118) e ex1
  refine ⟨m2,?_,?_⟩
  · exact obs0 (edge1.recorded rfl (.done _))
  refine ⟨l2,?_⟩
  · exact mem

theorem ifNotExhausted (cond : ¬(left = 0)) (e : Boundary c p s)
    (h : Waiting c p s t m 113 o.next)
    (z : Ready (storage c p s) c.q m left head) :
    ∃ u, Segment c.base c.caller t (phase c testPath) u ∧ Waiting c p s u m 115 o.next := by
  obtain ⟨l0,mem,old10,old11,old12,old13⟩ := h
  have v11at0 : t.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13]
  have ok0 : c.readable (c.actions+32) 8 := .inl ⟨rfl,4,by decide,rfl⟩
  have mem0 : t.mem = m.mem := mem
  let m1 := advanceRegister c.base 113 t .x16 (left)
  obtain ⟨edge0,l1⟩ := l0.load (j:=114) (ptr:=c.actions) (a:=c.actions+32) (word:=left) e
    (.Regidx 11) (.Regidx 16) 32 .x16 (fun w => w) rfl ok0 (alignRead e ok0) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans v11at0)) ((congrFun (sameRead p mem0) (c.actions+32)).trans z.budget) put16 rfl (by decide) rfl
  have obs0 : Recorded c (event c.base 113 (some (c.actions+32,8))) t m1 := by
    apply edge0.recorded
    change event c.base 113 ((t.regs.get? .x11).map (fun y => (y + (32#64),8))) = _
    rw [v11at0]; rfl
  have v16at1 : m1.regs.get? .x16 = some (left) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13]
  have ex1 := branch114 e l1 v16at1
  have dec1 : ¬((left) = (0#64)) := by exact cond
  dsimp only at ex1
  rw [if_neg dec1] at ex1
  let m2 := proceed c.base 114 m1
  obtain ⟨edge1,l2⟩ := l1.fall (j:=115) e rfl ex1
  refine ⟨m2,?_,?_⟩
  · exact obs0 (edge1.recorded rfl (.done _))
  refine ⟨l2,?_, ?_,?_,?_,?_⟩
  · exact mem
  all_goals simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,atStage,BitVec.add_zero,BitVec.zero_add,source,CtlIdontwant.entry]
  all_goals simp [word,BitVec.add_assoc]


end Libp2p.CtlIdontwant.RISCV64
