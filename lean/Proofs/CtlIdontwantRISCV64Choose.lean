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
theorem chooseWrap (hwrap : head+1 = c.q.slots) (e : Boundary c p s)
    (h : Pending c p s t m 93 o.next o.value o.length)
    (z : Ready (storage c p s) c.q m left head) :
    ∃ u, Segment c.base c.caller t (phase c choosePath ++ phase c wrapPath) u ∧ Header c p s u m o head := by
  obtain ⟨l0,mem,old10,old11,old12,old13,old14,old15⟩ := h
  have v11at0 : t.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  have ok0 : c.readable (c.actions+48) 8 := .inl ⟨rfl,6,by decide,rfl⟩
  have mem0 : t.mem = m.mem := mem
  let m1 := advanceRegister c.base 93 t .x16 (head)
  obtain ⟨edge0,l1⟩ := l0.load (j:=94) (ptr:=c.actions) (a:=c.actions+48) (word:=head) e
    (.Regidx 11) (.Regidx 16) 48 .x16 (fun w => w) rfl ok0 (alignRead e ok0) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans v11at0)) ((congrFun (sameRead p mem0) (c.actions+48)).trans z.cursor) put16 rfl (by decide) rfl
  have obs0 : Recorded c (event c.base 93 (some (c.actions+48,8))) t m1 := by
    apply edge0.recorded
    change event c.base 93 ((t.regs.get? .x11).map (fun y => (y + (48#64),8))) = _
    rw [v11at0]; rfl
  have ex1 := Observed.RISCV64.execute_addi (prepared c.base 94 m1) _ (.Regidx 0) (.Regidx 5) 48 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 94 m1) = .ok 0#64 _ from rfl) (put5 _ _)
  rw [BitVec.zero_add] at ex1
  let m2 := advanceRegister c.base 94 m1 .x5 (48#64)
  obtain ⟨edge1,l2⟩ := l1.writeReg (j:=95) e .x5 (48#64) rfl (by decide) rfl ex1
  have v16at2 : m2.regs.get? .x16 = some (head) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  have v5at2 : m2.regs.get? .x5 = some (48#64) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  have ex2 := ShellSize.RISCV64.execute_multiply (prepared c.base 95 m2)
    (.Regidx 16) (.Regidx 5) (.Regidx 28) _ _ _ (reg16 _ _ ((prepare_read (by decide)).trans v16at2)) (reg5 _ _ ((prepare_read (by decide)).trans v5at2)) (put28 _ _)
  let m3 := advanceRegister c.base 95 m2 .x28 (head*48)
  obtain ⟨edge2,l3⟩ := l2.writeReg (j:=96) e .x28 (head*48) rfl (by decide) rfl ex2
  have v28at3 : m3.regs.get? .x28 = some (head*48) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  have v12at3 : m3.regs.get? .x12 = some (c.ring) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  have ex3 := Observed.RISCV64.execute_add (prepared c.base 96 m3) _ (.Regidx 12) (.Regidx 28) (.Regidx 28) _ _
    (reg28 _ _ ((prepare_read (by decide)).trans v28at3)) (reg12 _ _ ((prepare_read (by decide)).trans v12at3)) (put28 _ _)
  let m4 := advanceRegister c.base 96 m3 .x28 ((head*48) + (c.ring))
  obtain ⟨edge3,l4⟩ := l3.writeReg (j:=97) e .x28 ((head*48) + (c.ring)) rfl (by decide) rfl ex3
  have v16at4 : m4.regs.get? .x16 = some (head) := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  have ex4 := Observed.RISCV64.execute_addi (prepared c.base 97 m4) _ (.Regidx 16) (.Regidx 16) 1 _
    (reg16 _ _ ((prepare_read (by decide)).trans v16at4)) (put16 _ _)
  let m5 := advanceRegister c.base 97 m4 .x16 ((head) + 1#64)
  obtain ⟨edge4,l5⟩ := l4.writeReg (j:=98) e .x16 ((head) + 1#64) rfl (by decide) rfl ex4
  have v11at5 : m5.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  have ok5 : c.readable (c.actions+16) 8 := .inl ⟨rfl,2,by decide,rfl⟩
  have mem5 : m5.mem = m.mem := mem
  let m6 := advanceRegister c.base 98 m5 .x5 (c.q.slots)
  obtain ⟨edge5,l6⟩ := l5.load (j:=99) (ptr:=c.actions) (a:=c.actions+16) (word:=c.q.slots) e
    (.Regidx 11) (.Regidx 5) 16 .x5 (fun w => w) rfl ok5 (alignRead e ok5) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans v11at5)) ((congrFun (sameRead p mem5) (c.actions+16)).trans z.slots) put5 rfl (by decide) rfl
  have obs5 : Recorded c (event c.base 98 (some (c.actions+16,8))) m5 m6 := by
    apply edge5.recorded
    change event c.base 98 ((m5.regs.get? .x11).map (fun y => (y + (16#64),8))) = _
    rw [v11at5]; rfl
  have v16at6 : m6.regs.get? .x16 = some ((head) + 1#64) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  have v5at6 : m6.regs.get? .x5 = some (c.q.slots) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  have ex6 := branch99 e l6 v16at6 v5at6
  have dec6 : ¬(((head) + 1#64) ≠ (c.q.slots)) := by exact fun hn => hn hwrap
  dsimp only at ex6
  rw [if_neg dec6] at ex6
  let m7 := proceed c.base 99 m6
  obtain ⟨edge6,l7⟩ := l6.fall (j:=100) e rfl ex6
  have ex7 := Observed.RISCV64.execute_addi (prepared c.base 100 m7) _ (.Regidx 0) (.Regidx 16) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 100 m7) = .ok 0#64 _ from rfl) (put16 _ _)
  rw [BitVec.zero_add] at ex7
  let m8 := advanceRegister c.base 100 m7 .x16 (0#64)
  obtain ⟨edge7,l8⟩ := l7.writeReg (j:=101) e .x16 (0#64) rfl (by decide) rfl ex7
  refine ⟨m8,?_,?_⟩
  · exact obs0 (edge1.recorded rfl (edge2.recorded rfl (edge3.recorded rfl (edge4.recorded rfl (obs5 (edge6.recorded rfl (edge7.recorded rfl (.done _))))))))
  refine ⟨⟨⟨l8,?_, ?_,?_,?_, ?_,?_,?_⟩,?_⟩,?_⟩
  · exact mem
  all_goals simp (disch := decide) only [m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,atStage,BitVec.add_zero,BitVec.zero_add,source,CtlIdontwant.entry,bump,hwrap,↓reduceIte]
  all_goals simp [word,BitVec.add_assoc]

theorem chooseNext (hwrap : head+1 ≠ c.q.slots) (e : Boundary c p s)
    (h : Pending c p s t m 93 o.next o.value o.length)
    (z : Ready (storage c p s) c.q m left head) :
    ∃ u, Segment c.base c.caller t (phase c choosePath) u ∧ Header c p s u m o head := by
  obtain ⟨l0,mem,old10,old11,old12,old13,old14,old15⟩ := h
  have v11at0 : t.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  have ok0 : c.readable (c.actions+48) 8 := .inl ⟨rfl,6,by decide,rfl⟩
  have mem0 : t.mem = m.mem := mem
  let m1 := advanceRegister c.base 93 t .x16 (head)
  obtain ⟨edge0,l1⟩ := l0.load (j:=94) (ptr:=c.actions) (a:=c.actions+48) (word:=head) e
    (.Regidx 11) (.Regidx 16) 48 .x16 (fun w => w) rfl ok0 (alignRead e ok0) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans v11at0)) ((congrFun (sameRead p mem0) (c.actions+48)).trans z.cursor) put16 rfl (by decide) rfl
  have obs0 : Recorded c (event c.base 93 (some (c.actions+48,8))) t m1 := by
    apply edge0.recorded
    change event c.base 93 ((t.regs.get? .x11).map (fun y => (y + (48#64),8))) = _
    rw [v11at0]; rfl
  have ex1 := Observed.RISCV64.execute_addi (prepared c.base 94 m1) _ (.Regidx 0) (.Regidx 5) 48 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 94 m1) = .ok 0#64 _ from rfl) (put5 _ _)
  rw [BitVec.zero_add] at ex1
  let m2 := advanceRegister c.base 94 m1 .x5 (48#64)
  obtain ⟨edge1,l2⟩ := l1.writeReg (j:=95) e .x5 (48#64) rfl (by decide) rfl ex1
  have v16at2 : m2.regs.get? .x16 = some (head) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  have v5at2 : m2.regs.get? .x5 = some (48#64) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  have ex2 := ShellSize.RISCV64.execute_multiply (prepared c.base 95 m2)
    (.Regidx 16) (.Regidx 5) (.Regidx 28) _ _ _ (reg16 _ _ ((prepare_read (by decide)).trans v16at2)) (reg5 _ _ ((prepare_read (by decide)).trans v5at2)) (put28 _ _)
  let m3 := advanceRegister c.base 95 m2 .x28 (head*48)
  obtain ⟨edge2,l3⟩ := l2.writeReg (j:=96) e .x28 (head*48) rfl (by decide) rfl ex2
  have v28at3 : m3.regs.get? .x28 = some (head*48) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  have v12at3 : m3.regs.get? .x12 = some (c.ring) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  have ex3 := Observed.RISCV64.execute_add (prepared c.base 96 m3) _ (.Regidx 12) (.Regidx 28) (.Regidx 28) _ _
    (reg28 _ _ ((prepare_read (by decide)).trans v28at3)) (reg12 _ _ ((prepare_read (by decide)).trans v12at3)) (put28 _ _)
  let m4 := advanceRegister c.base 96 m3 .x28 ((head*48) + (c.ring))
  obtain ⟨edge3,l4⟩ := l3.writeReg (j:=97) e .x28 ((head*48) + (c.ring)) rfl (by decide) rfl ex3
  have v16at4 : m4.regs.get? .x16 = some (head) := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  have ex4 := Observed.RISCV64.execute_addi (prepared c.base 97 m4) _ (.Regidx 16) (.Regidx 16) 1 _
    (reg16 _ _ ((prepare_read (by decide)).trans v16at4)) (put16 _ _)
  let m5 := advanceRegister c.base 97 m4 .x16 ((head) + 1#64)
  obtain ⟨edge4,l5⟩ := l4.writeReg (j:=98) e .x16 ((head) + 1#64) rfl (by decide) rfl ex4
  have v11at5 : m5.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  have ok5 : c.readable (c.actions+16) 8 := .inl ⟨rfl,2,by decide,rfl⟩
  have mem5 : m5.mem = m.mem := mem
  let m6 := advanceRegister c.base 98 m5 .x5 (c.q.slots)
  obtain ⟨edge5,l6⟩ := l5.load (j:=99) (ptr:=c.actions) (a:=c.actions+16) (word:=c.q.slots) e
    (.Regidx 11) (.Regidx 5) 16 .x5 (fun w => w) rfl ok5 (alignRead e ok5) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans v11at5)) ((congrFun (sameRead p mem5) (c.actions+16)).trans z.slots) put5 rfl (by decide) rfl
  have obs5 : Recorded c (event c.base 98 (some (c.actions+16,8))) m5 m6 := by
    apply edge5.recorded
    change event c.base 98 ((m5.regs.get? .x11).map (fun y => (y + (16#64),8))) = _
    rw [v11at5]; rfl
  have v16at6 : m6.regs.get? .x16 = some ((head) + 1#64) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  have v5at6 : m6.regs.get? .x5 = some (c.q.slots) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  have ex6 := branch99 e l6 v16at6 v5at6
  have dec6 : ((head) + 1#64) ≠ (c.q.slots) := by exact hwrap
  dsimp only at ex6
  rw [if_pos dec6] at ex6
  let m7 := redirect c.base 99 101 m6
  obtain ⟨edge6,l7⟩ := l6.taken (j:=101) e ex6
  refine ⟨m7,?_,?_⟩
  · exact obs0 (edge1.recorded rfl (edge2.recorded rfl (edge3.recorded rfl (edge4.recorded rfl (obs5 (edge6.recorded rfl (.done _)))))))
  refine ⟨⟨⟨l7,?_, ?_,?_,?_, ?_,?_,?_⟩,?_⟩,?_⟩
  · exact mem
  all_goals simp (disch := decide) only [m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,atStage,BitVec.add_zero,BitVec.zero_add,source,CtlIdontwant.entry,bump,hwrap,↓reduceIte]
  all_goals simp [word,BitVec.add_assoc]

theorem moveHead (e : Boundary c p s)
    (h : Header c p s t m o head)
    (_z : Ready (storage c p s) c.q m left head) :
    ∃ u, Segment c.base c.caller t (phase c movePath) u ∧ Copying c p s u (storeWord p m (c.actions+48) (bump c.q head)) 102 o.next o.value o.length (entry c.ring head) := by
  obtain ⟨⟨⟨l0,mem,old10,old11,old12,old13,old14,old15⟩,old28⟩,old16⟩ := h
  have v11at0 : t.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old28,old16]
  have v16at0 : t.regs.get? .x16 = some (bump c.q head) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old28,old16]
  have ok0 : c.writable ((c.actions)+48) := .inr (.inl rfl)
  let m1 := storeAdvanced p c.base 101 t ((c.actions)+48) (bump c.q head)
  obtain ⟨edge0,l1⟩ := l0.store (j:=102) (word:=bump c.q head) (ptr:=c.actions) (a:=(c.actions)+48) e
    (.Regidx 16) (.Regidx 11) 48 rfl ok0 (alignWrite e ok0) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans v11at0)) (reg16 _ _ ((prepare_read (by decide)).trans v16at0)) rfl
  have store0 : t.mem = m.mem := mem
  have obs0 : Recorded c (event c.base 101 (some ((c.actions)+48,8))) t m1 := by
    apply edge0.recorded
    change event c.base 101 ((t.regs.get? .x11).map (fun y => (y + (48#64),8))) = _
    rw [v11at0]; rfl
  refine ⟨m1,?_,?_⟩
  · exact obs0 (.done _)
  refine ⟨⟨l1,?_, ?_,?_,?_, ?_,?_,?_⟩,?_⟩
  · exact storeEq store0 ((c.actions)+48) (bump c.q head) p
  all_goals simp (disch := decide) only [m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old28,old16,atStage,BitVec.add_zero,BitVec.zero_add,source,CtlIdontwant.entry]
  all_goals simp [word,BitVec.add_assoc]


end Libp2p.CtlIdontwant.RISCV64
