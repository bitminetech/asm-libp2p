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

theorem copyMore {cur x len dst : Word} (bound : x.toNat < c.q.input.length)
    (inside : ByteTarget (storage c p s) c.q dst) (cond : len-1 ≠ 0) (e : Boundary c p s)
    (h : Copying c p s t m 106 cur x len dst)
    (z : Ready (storage c p s) c.q m left head) :
    ∃ u, Segment c.base c.caller t (phase c copyPath x dst) u ∧ Copying c p s u (storeByte p m dst (byteAt c.q x.toNat)) 106 cur (x+1) (len-1) (dst+1) := by
  obtain ⟨⟨l0,mem,old10,old11,old12,old13,old14,old15⟩,old28⟩ := h
  have v10at0 : t.regs.get? .x10 = some (source c.q c.request) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old28]
  have v14at0 : t.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old28]
  have ex0 := Observed.RISCV64.execute_add (prepared c.base 106 t) _ (.Regidx 14) (.Regidx 10) (.Regidx 5) _ _
    (reg10 _ _ ((prepare_read (by decide)).trans v10at0)) (reg14 _ _ ((prepare_read (by decide)).trans v14at0)) (put5 _ _)
  let m1 := advanceRegister c.base 106 t .x5 ((source c.q c.request) + (x))
  obtain ⟨edge0,l1⟩ := l0.writeReg (j:=107) e .x5 ((source c.q c.request) + (x)) rfl (by decide) rfl ex0
  have v5at1 : m1.regs.get? .x5 = some ((source c.q c.request) + (x)) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old28]
  have boundX := currentData e z x.toNat bound
  rw [show word x.toNat = x by simp [word]] at boundX
  have ok1 : c.readable (source c.q c.request+x) 1 := .inr ⟨rfl,x.toNat,bound,by simp [word]⟩
  have byteRead : (p.view m1).byteAt (source c.q c.request+x) = byteAt c.q x.toNat :=
    (viewEq (t:=m1) (m:=m) p mem _).trans boundX
  let m2 := advanceRegister c.base 107 m1 .x16 ((byteAt c.q x.toNat).setWidth 64)
  obtain ⟨edge1,l2⟩ := l1.loadByte (j:=108) (ptr:=source c.q c.request+x) e 0 rfl ok1 (BitVec.add_zero _) v5at1 byteRead rfl
  have obs1 : Recorded c (event c.base 107 (some (source c.q c.request+x,1))) m1 m2 := by
    apply edge1.recorded
    change event c.base 107 ((m1.regs.get? .x5).map (fun y => (y + (0#64),1))) = _
    rw [v5at1]; simp
  have v28at2 : m2.regs.get? .x28 = some (dst) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old28]
  have v16at2 : m2.regs.get? .x16 = some ((byteAt c.q x.toNat).setWidth 64) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old28]
  let m3 := advanceByte p c.base m2 dst (byteAt c.q x.toNat)
  obtain ⟨edge2,l3⟩ := l2.storeByte e inside (byteAt c.q x.toNat) v28at2 v16at2
  have same : m2.mem = m.mem := mem
  have after : m3.mem = (storeByte p m dst (byteAt c.q x.toNat)).mem := by
    change (storeByte p m2 dst (byteAt c.q x.toNat)).mem = _
    simp [storeByte,patchByte,same]
  have obs2 : Recorded c (event c.base 108 (some (dst,1))) m2 m3 := by
    apply edge2.recorded
    change event c.base 108 ((m2.regs.get? .x28).map (fun y => (y + (0#64),1))) = _
    rw [v28at2]; simp
  have v14at3 : m3.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old28]
  have ex3 := Observed.RISCV64.execute_addi (prepared c.base 109 m3) _ (.Regidx 14) (.Regidx 14) 1 _
    (reg14 _ _ ((prepare_read (by decide)).trans v14at3)) (put14 _ _)
  let m4 := advanceRegister c.base 109 m3 .x14 ((x) + 1#64)
  obtain ⟨edge3,l4⟩ := l3.writeReg (j:=110) e .x14 ((x) + 1#64) rfl (by decide) rfl ex3
  have v28at4 : m4.regs.get? .x28 = some (dst) := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old28]
  have ex4 := Observed.RISCV64.execute_addi (prepared c.base 110 m4) _ (.Regidx 28) (.Regidx 28) 1 _
    (reg28 _ _ ((prepare_read (by decide)).trans v28at4)) (put28 _ _)
  let m5 := advanceRegister c.base 110 m4 .x28 ((dst) + 1#64)
  obtain ⟨edge4,l5⟩ := l4.writeReg (j:=111) e .x28 ((dst) + 1#64) rfl (by decide) rfl ex4
  have v15at5 : m5.regs.get? .x15 = some (len) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old28]
  have ex5 := Observed.RISCV64.execute_addi (prepared c.base 111 m5) _ (.Regidx 15) (.Regidx 15) 4095 _
    (reg15 _ _ ((prepare_read (by decide)).trans v15at5)) (put15 _ _)
  erw [minusOne] at ex5
  let m6 := advanceRegister c.base 111 m5 .x15 ((len) - 1)
  obtain ⟨edge5,l6⟩ := l5.writeReg (j:=112) e .x15 ((len) - 1) rfl (by decide) rfl ex5
  have v15at6 : m6.regs.get? .x15 = some ((len) - 1) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old28]
  have ex6 := branch112 e l6 v15at6
  have dec6 : ((len) - 1) ≠ (0#64) := by exact cond
  dsimp only at ex6
  rw [if_pos dec6] at ex6
  let m7 := redirect c.base 112 106 m6
  obtain ⟨edge6,l7⟩ := l6.taken (j:=106) e ex6
  refine ⟨m7,?_,?_⟩
  · exact edge0.recorded rfl (obs1 (obs2 (edge3.recorded rfl (edge4.recorded rfl (edge5.recorded rfl (edge6.recorded rfl (.done _)))))))
  refine ⟨⟨l7,?_, ?_,?_,?_, ?_,?_,?_⟩,?_⟩
  · exact after
  all_goals simp (disch := decide) only [m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old28,atStage,BitVec.add_zero,BitVec.zero_add,source,CtlIdontwant.entry]
  all_goals simp [word,BitVec.add_assoc]

theorem copyLast {cur x len dst : Word} (bound : x.toNat < c.q.input.length)
    (inside : ByteTarget (storage c p s) c.q dst) (cond : len-1 = 0) (e : Boundary c p s)
    (h : Copying c p s t m 106 cur x len dst)
    (z : Ready (storage c p s) c.q m left head) :
    ∃ u, Segment c.base c.caller t (phase c copyPath x dst) u ∧ Waiting c p s u (storeByte p m dst (byteAt c.q x.toNat)) 113 cur := by
  obtain ⟨⟨l0,mem,old10,old11,old12,old13,old14,old15⟩,old28⟩ := h
  have v10at0 : t.regs.get? .x10 = some (source c.q c.request) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old28]
  have v14at0 : t.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old28]
  have ex0 := Observed.RISCV64.execute_add (prepared c.base 106 t) _ (.Regidx 14) (.Regidx 10) (.Regidx 5) _ _
    (reg10 _ _ ((prepare_read (by decide)).trans v10at0)) (reg14 _ _ ((prepare_read (by decide)).trans v14at0)) (put5 _ _)
  let m1 := advanceRegister c.base 106 t .x5 ((source c.q c.request) + (x))
  obtain ⟨edge0,l1⟩ := l0.writeReg (j:=107) e .x5 ((source c.q c.request) + (x)) rfl (by decide) rfl ex0
  have v5at1 : m1.regs.get? .x5 = some ((source c.q c.request) + (x)) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old28]
  have boundX := currentData e z x.toNat bound
  rw [show word x.toNat = x by simp [word]] at boundX
  have ok1 : c.readable (source c.q c.request+x) 1 := .inr ⟨rfl,x.toNat,bound,by simp [word]⟩
  have byteRead : (p.view m1).byteAt (source c.q c.request+x) = byteAt c.q x.toNat :=
    (viewEq (t:=m1) (m:=m) p mem _).trans boundX
  let m2 := advanceRegister c.base 107 m1 .x16 ((byteAt c.q x.toNat).setWidth 64)
  obtain ⟨edge1,l2⟩ := l1.loadByte (j:=108) (ptr:=source c.q c.request+x) e 0 rfl ok1 (BitVec.add_zero _) v5at1 byteRead rfl
  have obs1 : Recorded c (event c.base 107 (some (source c.q c.request+x,1))) m1 m2 := by
    apply edge1.recorded
    change event c.base 107 ((m1.regs.get? .x5).map (fun y => (y + (0#64),1))) = _
    rw [v5at1]; simp
  have v28at2 : m2.regs.get? .x28 = some (dst) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old28]
  have v16at2 : m2.regs.get? .x16 = some ((byteAt c.q x.toNat).setWidth 64) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old28]
  let m3 := advanceByte p c.base m2 dst (byteAt c.q x.toNat)
  obtain ⟨edge2,l3⟩ := l2.storeByte e inside (byteAt c.q x.toNat) v28at2 v16at2
  have same : m2.mem = m.mem := mem
  have after : m3.mem = (storeByte p m dst (byteAt c.q x.toNat)).mem := by
    change (storeByte p m2 dst (byteAt c.q x.toNat)).mem = _
    simp [storeByte,patchByte,same]
  have obs2 : Recorded c (event c.base 108 (some (dst,1))) m2 m3 := by
    apply edge2.recorded
    change event c.base 108 ((m2.regs.get? .x28).map (fun y => (y + (0#64),1))) = _
    rw [v28at2]; simp
  have v14at3 : m3.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old28]
  have ex3 := Observed.RISCV64.execute_addi (prepared c.base 109 m3) _ (.Regidx 14) (.Regidx 14) 1 _
    (reg14 _ _ ((prepare_read (by decide)).trans v14at3)) (put14 _ _)
  let m4 := advanceRegister c.base 109 m3 .x14 ((x) + 1#64)
  obtain ⟨edge3,l4⟩ := l3.writeReg (j:=110) e .x14 ((x) + 1#64) rfl (by decide) rfl ex3
  have v28at4 : m4.regs.get? .x28 = some (dst) := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old28]
  have ex4 := Observed.RISCV64.execute_addi (prepared c.base 110 m4) _ (.Regidx 28) (.Regidx 28) 1 _
    (reg28 _ _ ((prepare_read (by decide)).trans v28at4)) (put28 _ _)
  let m5 := advanceRegister c.base 110 m4 .x28 ((dst) + 1#64)
  obtain ⟨edge4,l5⟩ := l4.writeReg (j:=111) e .x28 ((dst) + 1#64) rfl (by decide) rfl ex4
  have v15at5 : m5.regs.get? .x15 = some (len) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old28]
  have ex5 := Observed.RISCV64.execute_addi (prepared c.base 111 m5) _ (.Regidx 15) (.Regidx 15) 4095 _
    (reg15 _ _ ((prepare_read (by decide)).trans v15at5)) (put15 _ _)
  erw [minusOne] at ex5
  let m6 := advanceRegister c.base 111 m5 .x15 ((len) - 1)
  obtain ⟨edge5,l6⟩ := l5.writeReg (j:=112) e .x15 ((len) - 1) rfl (by decide) rfl ex5
  have v15at6 : m6.regs.get? .x15 = some ((len) - 1) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old28]
  have ex6 := branch112 e l6 v15at6
  have dec6 : ¬(((len) - 1) ≠ (0#64)) := by exact fun hn => hn cond
  dsimp only at ex6
  rw [if_neg dec6] at ex6
  let m7 := proceed c.base 112 m6
  obtain ⟨edge6,l7⟩ := l6.fall (j:=113) e rfl ex6
  refine ⟨m7,?_,?_⟩
  · exact edge0.recorded rfl (obs1 (obs2 (edge3.recorded rfl (edge4.recorded rfl (edge5.recorded rfl (edge6.recorded rfl (.done _)))))))
  refine ⟨l7,?_, ?_,?_,?_,?_⟩
  · exact after
  all_goals simp (disch := decide) only [m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,byte_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old28,atStage,BitVec.add_zero,BitVec.zero_add,source,CtlIdontwant.entry]
  all_goals simp [word,BitVec.add_assoc]


end Libp2p.CtlIdontwant.RISCV64
