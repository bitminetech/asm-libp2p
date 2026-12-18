import Proofs.MplexEmitRISCV64Bytes
import Proofs.MplexEmitRISCV64Branch
noncomputable section
namespace Libp2p.MplexEmit.RISCV64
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


open SeenFind (AtByte)
open MsPut.RISCV64 (writeByte)
open IdxFind.RISCV64 (reg28 put28 reg29 put29 reg30 put30 reg31 put31)
variable {m n : Machine} {rs : List Record} {z : Spot}

def atKey (c : Call) (g : Cursor) (h : Header)
    (loc : Fin 168) (src out : Word) (count : Nat) (t : Machine) : Prop :=
  t.regs.get? .PC = some (sitePC c.base loc) ∧
  t.regs.get? .x2 = some (c.frame) ∧
  t.regs.get? .x9 = some ((c.actions+c.q.skip)) ∧
  t.regs.get? .x18 = some ((c.buffers.stream c.q)) ∧
  t.regs.get? .x20 = some ((c.actions+c.q.skip+c.q.capacity)) ∧
  t.regs.get? .x21 = some (g.flags) ∧
  t.regs.get? .x22 = some (c.q.id) ∧
  t.regs.get? .x25 = some (c.state) ∧
  t.regs.get? .x26 = some (c.receipt) ∧
  t.regs.get? .x19 = some ((c.buffers.pos c.q g)) ∧
  t.regs.get? .x23 = some (h.kind) ∧
  t.regs.get? .x24 = some (h.length) ∧
  t.regs.get? .x12 = some (src) ∧
  t.regs.get? .x10 = some (out) ∧
  t.regs.get? .x11 = some ((word count))

theorem oneKey (e : Boundary c p s) (g : Cursor) (h : Header)
    (src out : Word) (l : Nat) (hl : l < 20) (x : BitVec 8)
    (f : Frame c p s t) (atLoop : atKey c g h 99 src out (l+1) t)
    (hx : c.localMem.Contains src) (hd : c.actionMem.Contains out)
    (value : (p.view t).byteAt src = x) :
    ∃ u, Segment c.base c.caller t (block c.base c.state c.frame c.request c.actions c.receipt c.q g src out [99, 100, 101, 102, 103, 104]) u ∧
      u.mem = (writeByte p t out x).mem ∧ Frame c p s u ∧
      atKey c g h (if l = 0 then 105 else 99) (src+1) (out+1) l u := by
  have down : word (l+1) + 18446744073709551615#64 = word l := by unfold word; bv_omega
  obtain ⟨pc,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11⟩ := atLoop
  have l99 : Live c p s t 99 := f.live e pc
  let m99 := t
  have ptr99 : m99.regs.get? .x12 = some (src) := by
    simp (disch := decide) only [m99,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11] <;> rfl
  let m100 := advanceRegister c.base 99 m99 .x13 (x.setWidth 64)
  obtain ⟨r99,l100⟩ := loadWireByte (j:=100) e l99 0 rfl rfl ptr99 hx
    (by change src + 0#64 = src; simp only [BitVec.add_zero,down]) value
  let m101 := storedByte c p 100 m100 out x
  have dst100 : m100.regs.get? .x10 = some (out) := by
    simp (disch := decide) only [m100,m99,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11] <;> rfl
  have val100 : m100.regs.get? .x13 = some ((x.setWidth 64)) := by
    simp (disch := decide) only [m100,m99,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11] <;> rfl
  obtain ⟨r100,l101⟩ := storeWireByte (x:=x) (j:=101) e l100 0 rfl rfl dst100 hd
    (show out + 0#64 = out by simp) val100
  have src101 : m101.regs.get? .x12 = some (src) := by
    simp (disch := decide) only [m101,m100,m99,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11] <;> rfl
  have ex101 := Observed.RISCV64.execute_addi (prepared c.base 101 m101) _ (.Regidx 12) (.Regidx 12) 1 _
    (reg12 _ _ ((prepare_read (by decide)).trans src101)) (put12 _ _)
  let m102 := advanceRegister c.base 101 m101 .x12 (src + 1#64)
  obtain ⟨h101,l102⟩ := l101.writeReg (j:=102) e .x12 (src + 1#64) rfl (by decide) rfl ex101
  have r101 : Recorded c (event c.base 101) m101 m102 := h101.recorded rfl
  have src102 : m102.regs.get? .x10 = some (out) := by
    simp (disch := decide) only [m102,m101,m100,m99,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11] <;> rfl
  have ex102 := Observed.RISCV64.execute_addi (prepared c.base 102 m102) _ (.Regidx 10) (.Regidx 10) 1 _
    (reg10 _ _ ((prepare_read (by decide)).trans src102)) (put10 _ _)
  let m103 := advanceRegister c.base 102 m102 .x10 (out + 1#64)
  obtain ⟨h102,l103⟩ := l102.writeReg (j:=103) e .x10 (out + 1#64) rfl (by decide) rfl ex102
  have r102 : Recorded c (event c.base 102) m102 m103 := h102.recorded rfl
  have src103 : m103.regs.get? .x11 = some ((word (l+1))) := by
    simp (disch := decide) only [m103,m102,m101,m100,m99,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11] <;> rfl
  have ex103 := Observed.RISCV64.execute_addi (prepared c.base 103 m103) _ (.Regidx 11) (.Regidx 11) 4095 _
    (reg11 _ _ ((prepare_read (by decide)).trans src103)) (put11 _ _)
  let m104 := advanceRegister c.base 103 m103 .x11 ((word (l+1)) + 18446744073709551615#64)
  obtain ⟨h103,l104⟩ := l103.writeReg (j:=104) e .x11 ((word (l+1)) + 18446744073709551615#64) rfl (by decide) rfl ex103
  have r103 : Recorded c (event c.base 103) m103 m104 := h103.recorded rfl
  have d : Delta p c.rest t (writeByte p t out x) :=
    ChunkTake.RISCV64.Delta.byte (ChunkTake.RISCV64.Delta.refl _ _ _) (Or.inr (Or.inr (Or.inr (Or.inl hd)))) x
  by_cases hz : l = 0
  · have lhs104 : m104.regs.get? .x11 = some (((word (l+1)) + 18446744073709551615#64)) := by
      simp (disch := decide) only [m104,m103,m102,m101,m100,m99,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11] <;> rfl
    have br104 := branch104 e l104 lhs104
    dsimp only at br104
    have test104 : ¬(((word (l+1)) + 18446744073709551615#64) ≠ 0#64) := by rw [down]; simp [hz,word]
    erw [if_neg test104] at br104
    let m105 := proceed c.base 104 m104
    obtain ⟨h104,l105⟩ := l104.fall (j:=105) e rfl br104
    have r104 : Recorded c (event c.base 104) m104 m105 := h104.recorded rfl
    have seg : Segment c.base c.caller t (block c.base c.state c.frame c.request c.actions c.receipt c.q g src out [99, 100, 101, 102, 103, 104]) m105 :=
      r99 (r100 (r101 (r102 (r103 (r104 (.done _))))))
    refine ⟨m105,seg,rfl,f.more e l105.stable (d.same rfl),?_⟩
    rw [if_pos hz]
    refine ⟨l105.pc,?_⟩
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
    · simp (disch := decide) only [m105,m104,m103,m102,m101,m100,m99,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11,down] <;> rfl
    · simp (disch := decide) only [m105,m104,m103,m102,m101,m100,m99,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11,down] <;> rfl
    · simp (disch := decide) only [m105,m104,m103,m102,m101,m100,m99,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11,down] <;> rfl
    · simp (disch := decide) only [m105,m104,m103,m102,m101,m100,m99,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11,down] <;> rfl
    · simp (disch := decide) only [m105,m104,m103,m102,m101,m100,m99,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11,down] <;> rfl
    · simp (disch := decide) only [m105,m104,m103,m102,m101,m100,m99,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11,down] <;> rfl
    · simp (disch := decide) only [m105,m104,m103,m102,m101,m100,m99,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11,down] <;> rfl
    · simp (disch := decide) only [m105,m104,m103,m102,m101,m100,m99,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11,down] <;> rfl
    · simp (disch := decide) only [m105,m104,m103,m102,m101,m100,m99,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11,down] <;> rfl
    · simp (disch := decide) only [m105,m104,m103,m102,m101,m100,m99,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11,down] <;> rfl
    · simp (disch := decide) only [m105,m104,m103,m102,m101,m100,m99,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11,down] <;> rfl
    · simp (disch := decide) only [m105,m104,m103,m102,m101,m100,m99,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11,down] <;> rfl
    · simp (disch := decide) only [m105,m104,m103,m102,m101,m100,m99,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11,down] <;> rfl
    · simp (disch := decide) only [m105,m104,m103,m102,m101,m100,m99,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11,down] <;> rfl
  · have lhs104 : m104.regs.get? .x11 = some (((word (l+1)) + 18446744073709551615#64)) := by
      simp (disch := decide) only [m104,m103,m102,m101,m100,m99,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11] <;> rfl
    have br104 := branch104 e l104 lhs104
    dsimp only at br104
    have test104 : ((word (l+1)) + 18446744073709551615#64) ≠ 0#64 := by rw [down]; unfold word; bv_omega
    erw [if_pos test104] at br104
    let m106 := redirect c.base 104 99 m104
    obtain ⟨h104,l106⟩ := l104.taken (j:=99) e br104
    have r104 : Recorded c (event c.base 104) m104 m106 := h104.recorded rfl
    have seg : Segment c.base c.caller t (block c.base c.state c.frame c.request c.actions c.receipt c.q g src out [99, 100, 101, 102, 103, 104]) m106 :=
      r99 (r100 (r101 (r102 (r103 (r104 (.done _))))))
    refine ⟨m106,seg,rfl,f.more e l106.stable (d.same rfl),?_⟩
    rw [if_neg hz]
    refine ⟨l106.pc,?_⟩
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
    · simp (disch := decide) only [m106,m104,m103,m102,m101,m100,m99,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11,down] <;> rfl
    · simp (disch := decide) only [m106,m104,m103,m102,m101,m100,m99,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11,down] <;> rfl
    · simp (disch := decide) only [m106,m104,m103,m102,m101,m100,m99,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11,down] <;> rfl
    · simp (disch := decide) only [m106,m104,m103,m102,m101,m100,m99,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11,down] <;> rfl
    · simp (disch := decide) only [m106,m104,m103,m102,m101,m100,m99,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11,down] <;> rfl
    · simp (disch := decide) only [m106,m104,m103,m102,m101,m100,m99,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11,down] <;> rfl
    · simp (disch := decide) only [m106,m104,m103,m102,m101,m100,m99,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11,down] <;> rfl
    · simp (disch := decide) only [m106,m104,m103,m102,m101,m100,m99,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11,down] <;> rfl
    · simp (disch := decide) only [m106,m104,m103,m102,m101,m100,m99,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11,down] <;> rfl
    · simp (disch := decide) only [m106,m104,m103,m102,m101,m100,m99,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11,down] <;> rfl
    · simp (disch := decide) only [m106,m104,m103,m102,m101,m100,m99,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11,down] <;> rfl
    · simp (disch := decide) only [m106,m104,m103,m102,m101,m100,m99,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11,down] <;> rfl
    · simp (disch := decide) only [m106,m104,m103,m102,m101,m100,m99,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11,down] <;> rfl
    · simp (disch := decide) only [m106,m104,m103,m102,m101,m100,m99,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11,down] <;> rfl
def atLen (c : Call) (g : Cursor) (h : Header)
    (loc : Fin 168) (src out : Word) (count : Nat) (t : Machine) : Prop :=
  t.regs.get? .PC = some (sitePC c.base loc) ∧
  t.regs.get? .x2 = some (c.frame) ∧
  t.regs.get? .x9 = some ((c.actions+c.q.skip)) ∧
  t.regs.get? .x18 = some ((c.buffers.stream c.q)) ∧
  t.regs.get? .x20 = some ((c.actions+c.q.skip+c.q.capacity)) ∧
  t.regs.get? .x21 = some (g.flags) ∧
  t.regs.get? .x22 = some (c.q.id) ∧
  t.regs.get? .x25 = some (c.state) ∧
  t.regs.get? .x26 = some (c.receipt) ∧
  t.regs.get? .x19 = some ((c.buffers.pos c.q g)) ∧
  t.regs.get? .x23 = some (h.kind) ∧
  t.regs.get? .x24 = some (h.length) ∧
  t.regs.get? .x12 = some (src) ∧
  t.regs.get? .x10 = some (out) ∧
  t.regs.get? .x11 = some ((word count))

theorem oneLen (e : Boundary c p s) (g : Cursor) (h : Header)
    (src out : Word) (l : Nat) (hl : l < 20) (x : BitVec 8)
    (f : Frame c p s t) (atLoop : atLen c g h 107 src out (l+1) t)
    (hx : c.localMem.Contains src) (hd : c.actionMem.Contains out)
    (value : (p.view t).byteAt src = x) :
    ∃ u, Segment c.base c.caller t (block c.base c.state c.frame c.request c.actions c.receipt c.q g src out [107, 108, 109, 110, 111, 112]) u ∧
      u.mem = (writeByte p t out x).mem ∧ Frame c p s u ∧
      atLen c g h (if l = 0 then 113 else 107) (src+1) (out+1) l u := by
  have down : word (l+1) + 18446744073709551615#64 = word l := by unfold word; bv_omega
  obtain ⟨pc,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11⟩ := atLoop
  have l107 : Live c p s t 107 := f.live e pc
  let m107 := t
  have ptr107 : m107.regs.get? .x12 = some (src) := by
    simp (disch := decide) only [m107,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11] <;> rfl
  let m108 := advanceRegister c.base 107 m107 .x13 (x.setWidth 64)
  obtain ⟨r107,l108⟩ := loadWireByte (j:=108) e l107 0 rfl rfl ptr107 hx
    (by change src + 0#64 = src; simp only [BitVec.add_zero,down]) value
  let m109 := storedByte c p 108 m108 out x
  have dst108 : m108.regs.get? .x10 = some (out) := by
    simp (disch := decide) only [m108,m107,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11] <;> rfl
  have val108 : m108.regs.get? .x13 = some ((x.setWidth 64)) := by
    simp (disch := decide) only [m108,m107,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11] <;> rfl
  obtain ⟨r108,l109⟩ := storeWireByte (x:=x) (j:=109) e l108 0 rfl rfl dst108 hd
    (show out + 0#64 = out by simp) val108
  have src109 : m109.regs.get? .x12 = some (src) := by
    simp (disch := decide) only [m109,m108,m107,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11] <;> rfl
  have ex109 := Observed.RISCV64.execute_addi (prepared c.base 109 m109) _ (.Regidx 12) (.Regidx 12) 1 _
    (reg12 _ _ ((prepare_read (by decide)).trans src109)) (put12 _ _)
  let m110 := advanceRegister c.base 109 m109 .x12 (src + 1#64)
  obtain ⟨h109,l110⟩ := l109.writeReg (j:=110) e .x12 (src + 1#64) rfl (by decide) rfl ex109
  have r109 : Recorded c (event c.base 109) m109 m110 := h109.recorded rfl
  have src110 : m110.regs.get? .x10 = some (out) := by
    simp (disch := decide) only [m110,m109,m108,m107,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11] <;> rfl
  have ex110 := Observed.RISCV64.execute_addi (prepared c.base 110 m110) _ (.Regidx 10) (.Regidx 10) 1 _
    (reg10 _ _ ((prepare_read (by decide)).trans src110)) (put10 _ _)
  let m111 := advanceRegister c.base 110 m110 .x10 (out + 1#64)
  obtain ⟨h110,l111⟩ := l110.writeReg (j:=111) e .x10 (out + 1#64) rfl (by decide) rfl ex110
  have r110 : Recorded c (event c.base 110) m110 m111 := h110.recorded rfl
  have src111 : m111.regs.get? .x11 = some ((word (l+1))) := by
    simp (disch := decide) only [m111,m110,m109,m108,m107,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11] <;> rfl
  have ex111 := Observed.RISCV64.execute_addi (prepared c.base 111 m111) _ (.Regidx 11) (.Regidx 11) 4095 _
    (reg11 _ _ ((prepare_read (by decide)).trans src111)) (put11 _ _)
  let m112 := advanceRegister c.base 111 m111 .x11 ((word (l+1)) + 18446744073709551615#64)
  obtain ⟨h111,l112⟩ := l111.writeReg (j:=112) e .x11 ((word (l+1)) + 18446744073709551615#64) rfl (by decide) rfl ex111
  have r111 : Recorded c (event c.base 111) m111 m112 := h111.recorded rfl
  have d : Delta p c.rest t (writeByte p t out x) :=
    ChunkTake.RISCV64.Delta.byte (ChunkTake.RISCV64.Delta.refl _ _ _) (Or.inr (Or.inr (Or.inr (Or.inl hd)))) x
  by_cases hz : l = 0
  · have lhs112 : m112.regs.get? .x11 = some (((word (l+1)) + 18446744073709551615#64)) := by
      simp (disch := decide) only [m112,m111,m110,m109,m108,m107,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11] <;> rfl
    have br112 := branch112 e l112 lhs112
    dsimp only at br112
    have test112 : ¬(((word (l+1)) + 18446744073709551615#64) ≠ 0#64) := by rw [down]; simp [hz,word]
    erw [if_neg test112] at br112
    let m113 := proceed c.base 112 m112
    obtain ⟨h112,l113⟩ := l112.fall (j:=113) e rfl br112
    have r112 : Recorded c (event c.base 112) m112 m113 := h112.recorded rfl
    have seg : Segment c.base c.caller t (block c.base c.state c.frame c.request c.actions c.receipt c.q g src out [107, 108, 109, 110, 111, 112]) m113 :=
      r107 (r108 (r109 (r110 (r111 (r112 (.done _))))))
    refine ⟨m113,seg,rfl,f.more e l113.stable (d.same rfl),?_⟩
    rw [if_pos hz]
    refine ⟨l113.pc,?_⟩
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
    · simp (disch := decide) only [m113,m112,m111,m110,m109,m108,m107,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11,down] <;> rfl
    · simp (disch := decide) only [m113,m112,m111,m110,m109,m108,m107,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11,down] <;> rfl
    · simp (disch := decide) only [m113,m112,m111,m110,m109,m108,m107,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11,down] <;> rfl
    · simp (disch := decide) only [m113,m112,m111,m110,m109,m108,m107,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11,down] <;> rfl
    · simp (disch := decide) only [m113,m112,m111,m110,m109,m108,m107,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11,down] <;> rfl
    · simp (disch := decide) only [m113,m112,m111,m110,m109,m108,m107,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11,down] <;> rfl
    · simp (disch := decide) only [m113,m112,m111,m110,m109,m108,m107,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11,down] <;> rfl
    · simp (disch := decide) only [m113,m112,m111,m110,m109,m108,m107,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11,down] <;> rfl
    · simp (disch := decide) only [m113,m112,m111,m110,m109,m108,m107,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11,down] <;> rfl
    · simp (disch := decide) only [m113,m112,m111,m110,m109,m108,m107,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11,down] <;> rfl
    · simp (disch := decide) only [m113,m112,m111,m110,m109,m108,m107,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11,down] <;> rfl
    · simp (disch := decide) only [m113,m112,m111,m110,m109,m108,m107,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11,down] <;> rfl
    · simp (disch := decide) only [m113,m112,m111,m110,m109,m108,m107,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11,down] <;> rfl
    · simp (disch := decide) only [m113,m112,m111,m110,m109,m108,m107,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11,down] <;> rfl
  · have lhs112 : m112.regs.get? .x11 = some (((word (l+1)) + 18446744073709551615#64)) := by
      simp (disch := decide) only [m112,m111,m110,m109,m108,m107,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11] <;> rfl
    have br112 := branch112 e l112 lhs112
    dsimp only at br112
    have test112 : ((word (l+1)) + 18446744073709551615#64) ≠ 0#64 := by rw [down]; unfold word; bv_omega
    erw [if_pos test112] at br112
    let m114 := redirect c.base 112 107 m112
    obtain ⟨h112,l114⟩ := l112.taken (j:=107) e br112
    have r112 : Recorded c (event c.base 112) m112 m114 := h112.recorded rfl
    have seg : Segment c.base c.caller t (block c.base c.state c.frame c.request c.actions c.receipt c.q g src out [107, 108, 109, 110, 111, 112]) m114 :=
      r107 (r108 (r109 (r110 (r111 (r112 (.done _))))))
    refine ⟨m114,seg,rfl,f.more e l114.stable (d.same rfl),?_⟩
    rw [if_neg hz]
    refine ⟨l114.pc,?_⟩
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
    · simp (disch := decide) only [m114,m112,m111,m110,m109,m108,m107,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11,down] <;> rfl
    · simp (disch := decide) only [m114,m112,m111,m110,m109,m108,m107,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11,down] <;> rfl
    · simp (disch := decide) only [m114,m112,m111,m110,m109,m108,m107,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11,down] <;> rfl
    · simp (disch := decide) only [m114,m112,m111,m110,m109,m108,m107,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11,down] <;> rfl
    · simp (disch := decide) only [m114,m112,m111,m110,m109,m108,m107,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11,down] <;> rfl
    · simp (disch := decide) only [m114,m112,m111,m110,m109,m108,m107,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11,down] <;> rfl
    · simp (disch := decide) only [m114,m112,m111,m110,m109,m108,m107,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11,down] <;> rfl
    · simp (disch := decide) only [m114,m112,m111,m110,m109,m108,m107,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11,down] <;> rfl
    · simp (disch := decide) only [m114,m112,m111,m110,m109,m108,m107,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11,down] <;> rfl
    · simp (disch := decide) only [m114,m112,m111,m110,m109,m108,m107,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11,down] <;> rfl
    · simp (disch := decide) only [m114,m112,m111,m110,m109,m108,m107,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11,down] <;> rfl
    · simp (disch := decide) only [m114,m112,m111,m110,m109,m108,m107,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11,down] <;> rfl
    · simp (disch := decide) only [m114,m112,m111,m110,m109,m108,m107,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11,down] <;> rfl
    · simp (disch := decide) only [m114,m112,m111,m110,m109,m108,m107,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k12,k10,k11,down] <;> rfl
def atName (c : Call) (g : Cursor) (_h : Header)
    (loc : Fin 168) (_src out : Word) (count : Nat) (t : Machine) : Prop :=
  t.regs.get? .PC = some (sitePC c.base loc) ∧
  t.regs.get? .x2 = some (c.frame) ∧
  t.regs.get? .x9 = some ((c.actions+c.q.skip)) ∧
  t.regs.get? .x18 = some ((c.buffers.stream c.q)) ∧
  t.regs.get? .x20 = some ((c.actions+c.q.skip+c.q.capacity)) ∧
  t.regs.get? .x21 = some (g.flags) ∧
  t.regs.get? .x22 = some (c.q.id) ∧
  t.regs.get? .x25 = some (c.state) ∧
  t.regs.get? .x26 = some (c.receipt) ∧
  t.regs.get? .x30 = some ((c.frame+112)) ∧
  t.regs.get? .x19 = some (out) ∧
  t.regs.get? .x24 = some ((word count))

theorem oneName (e : Boundary c p s) (g : Cursor) (h : Header)
    (src out : Word) (l : Nat) (hl : l < 20) (x : BitVec 8)
    (f : Frame c p s t) (atLoop : atName c g h 122 src out (l+1) t)
    (hs : c.frame+112 + word l = src) (hx : c.localMem.Contains src) (hd : c.actionMem.Contains out)
    (value : (p.view t).byteAt src = x) :
    ∃ u, Segment c.base c.caller t (block c.base c.state c.frame c.request c.actions c.receipt c.q g src out [122, 123, 124, 125, 126, 127]) u ∧
      u.mem = (writeByte p t out x).mem ∧ Frame c p s u ∧
      atName c g h (if l = 0 then 128 else 122) (src-1) (out+1) l u := by
  have down : word (l+1) + 18446744073709551615#64 = word l := by unfold word; bv_omega
  obtain ⟨pc,k2,k9,k18,k20,k21,k22,k25,k26,k30,k19,k24⟩ := atLoop
  have l122 : Live c p s t 122 := f.live e pc
  let m122 := t
  have src122 : m122.regs.get? .x24 = some ((word (l+1))) := by
    simp (disch := decide) only [m122,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k30,k19,k24] <;> rfl
  have ex122 := Observed.RISCV64.execute_addi (prepared c.base 122 m122) _ (.Regidx 24) (.Regidx 24) 4095 _
    (reg24 _ _ ((prepare_read (by decide)).trans src122)) (put24 _ _)
  let m123 := advanceRegister c.base 122 m122 .x24 ((word (l+1)) + 18446744073709551615#64)
  obtain ⟨h122,l123⟩ := l122.writeReg (j:=123) e .x24 ((word (l+1)) + 18446744073709551615#64) rfl (by decide) rfl ex122
  have r122 : Recorded c (event c.base 122) m122 m123 := h122.recorded rfl
  have lhs123 : m123.regs.get? .x30 = some ((c.frame+112)) := by
    simp (disch := decide) only [m123,m122,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k30,k19,k24] <;> rfl
  have rhs123 : m123.regs.get? .x24 = some (((word (l+1)) + 18446744073709551615#64)) := by
    simp (disch := decide) only [m123,m122,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k30,k19,k24] <;> rfl
  have ex123 := Observed.RISCV64.execute_add (prepared c.base 123 m123) _ (.Regidx 24) (.Regidx 30) (.Regidx 31) _ _
    (reg30 _ _ ((prepare_read (by decide)).trans lhs123)) (reg24 _ _ ((prepare_read (by decide)).trans rhs123)) (put31 _ _)
  let m124 := advanceRegister c.base 123 m123 .x31 ((c.frame+112) + ((word (l+1)) + 18446744073709551615#64))
  obtain ⟨h123,l124⟩ := l123.writeReg (j:=124) e .x31 ((c.frame+112) + ((word (l+1)) + 18446744073709551615#64)) rfl (by decide) rfl ex123
  have r123 : Recorded c (event c.base 123) m123 m124 := h123.recorded rfl
  have ptr124 : m124.regs.get? .x31 = some (((c.frame+112) + ((word (l+1)) + 18446744073709551615#64))) := by
    simp (disch := decide) only [m124,m123,m122,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k30,k19,k24] <;> rfl
  let m125 := advanceRegister c.base 124 m124 .x5 (x.setWidth 64)
  obtain ⟨r124,l125⟩ := loadNameByte (j:=125) e l124 0 rfl rfl ptr124 hx
    (by change ((c.frame+112) + ((word (l+1)) + 18446744073709551615#64)) + 0#64 = src; simp only [BitVec.add_zero,down,hs]) value
  let m126 := storedByte c p 125 m125 out x
  have dst125 : m125.regs.get? .x19 = some (out) := by
    simp (disch := decide) only [m125,m124,m123,m122,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k30,k19,k24] <;> rfl
  have val125 : m125.regs.get? .x5 = some ((x.setWidth 64)) := by
    simp (disch := decide) only [m125,m124,m123,m122,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k30,k19,k24] <;> rfl
  obtain ⟨r125,l126⟩ := storeNameByte (x:=x) (j:=126) e l125 0 rfl rfl dst125 hd
    (show out + 0#64 = out by simp) val125
  have src126 : m126.regs.get? .x19 = some (out) := by
    simp (disch := decide) only [m126,m125,m124,m123,m122,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k30,k19,k24] <;> rfl
  have ex126 := Observed.RISCV64.execute_addi (prepared c.base 126 m126) _ (.Regidx 19) (.Regidx 19) 1 _
    (reg19 _ _ ((prepare_read (by decide)).trans src126)) (put19 _ _)
  let m127 := advanceRegister c.base 126 m126 .x19 (out + 1#64)
  obtain ⟨h126,l127⟩ := l126.writeReg (j:=127) e .x19 (out + 1#64) rfl (by decide) rfl ex126
  have r126 : Recorded c (event c.base 126) m126 m127 := h126.recorded rfl
  have d : Delta p c.rest t (writeByte p t out x) :=
    ChunkTake.RISCV64.Delta.byte (ChunkTake.RISCV64.Delta.refl _ _ _) (Or.inr (Or.inr (Or.inr (Or.inl hd)))) x
  by_cases hz : l = 0
  · have lhs127 : m127.regs.get? .x24 = some (((word (l+1)) + 18446744073709551615#64)) := by
      simp (disch := decide) only [m127,m126,m125,m124,m123,m122,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k30,k19,k24] <;> rfl
    have br127 := branch127 e l127 lhs127
    dsimp only at br127
    have test127 : ¬(((word (l+1)) + 18446744073709551615#64) ≠ 0#64) := by rw [down]; simp [hz,word]
    erw [if_neg test127] at br127
    let m128 := proceed c.base 127 m127
    obtain ⟨h127,l128⟩ := l127.fall (j:=128) e rfl br127
    have r127 : Recorded c (event c.base 127) m127 m128 := h127.recorded rfl
    have seg : Segment c.base c.caller t (block c.base c.state c.frame c.request c.actions c.receipt c.q g src out [122, 123, 124, 125, 126, 127]) m128 :=
      r122 (r123 (r124 (r125 (r126 (r127 (.done _))))))
    refine ⟨m128,seg,rfl,f.more e l128.stable (d.same rfl),?_⟩
    rw [if_pos hz]
    refine ⟨l128.pc,?_⟩
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
    · simp (disch := decide) only [m128,m127,m126,m125,m124,m123,m122,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k30,k19,k24,down] <;> rfl
    · simp (disch := decide) only [m128,m127,m126,m125,m124,m123,m122,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k30,k19,k24,down] <;> rfl
    · simp (disch := decide) only [m128,m127,m126,m125,m124,m123,m122,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k30,k19,k24,down] <;> rfl
    · simp (disch := decide) only [m128,m127,m126,m125,m124,m123,m122,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k30,k19,k24,down] <;> rfl
    · simp (disch := decide) only [m128,m127,m126,m125,m124,m123,m122,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k30,k19,k24,down] <;> rfl
    · simp (disch := decide) only [m128,m127,m126,m125,m124,m123,m122,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k30,k19,k24,down] <;> rfl
    · simp (disch := decide) only [m128,m127,m126,m125,m124,m123,m122,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k30,k19,k24,down] <;> rfl
    · simp (disch := decide) only [m128,m127,m126,m125,m124,m123,m122,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k30,k19,k24,down] <;> rfl
    · simp (disch := decide) only [m128,m127,m126,m125,m124,m123,m122,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k30,k19,k24,down] <;> rfl
    · simp (disch := decide) only [m128,m127,m126,m125,m124,m123,m122,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k30,k19,k24,down] <;> rfl
    · simp (disch := decide) only [m128,m127,m126,m125,m124,m123,m122,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k30,k19,k24,down] <;> rfl
  · have lhs127 : m127.regs.get? .x24 = some (((word (l+1)) + 18446744073709551615#64)) := by
      simp (disch := decide) only [m127,m126,m125,m124,m123,m122,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k30,k19,k24] <;> rfl
    have br127 := branch127 e l127 lhs127
    dsimp only at br127
    have test127 : ((word (l+1)) + 18446744073709551615#64) ≠ 0#64 := by rw [down]; unfold word; bv_omega
    erw [if_pos test127] at br127
    let m129 := redirect c.base 127 122 m127
    obtain ⟨h127,l129⟩ := l127.taken (j:=122) e br127
    have r127 : Recorded c (event c.base 127) m127 m129 := h127.recorded rfl
    have seg : Segment c.base c.caller t (block c.base c.state c.frame c.request c.actions c.receipt c.q g src out [122, 123, 124, 125, 126, 127]) m129 :=
      r122 (r123 (r124 (r125 (r126 (r127 (.done _))))))
    refine ⟨m129,seg,rfl,f.more e l129.stable (d.same rfl),?_⟩
    rw [if_neg hz]
    refine ⟨l129.pc,?_⟩
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
    · simp (disch := decide) only [m129,m127,m126,m125,m124,m123,m122,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k30,k19,k24,down] <;> rfl
    · simp (disch := decide) only [m129,m127,m126,m125,m124,m123,m122,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k30,k19,k24,down] <;> rfl
    · simp (disch := decide) only [m129,m127,m126,m125,m124,m123,m122,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k30,k19,k24,down] <;> rfl
    · simp (disch := decide) only [m129,m127,m126,m125,m124,m123,m122,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k30,k19,k24,down] <;> rfl
    · simp (disch := decide) only [m129,m127,m126,m125,m124,m123,m122,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k30,k19,k24,down] <;> rfl
    · simp (disch := decide) only [m129,m127,m126,m125,m124,m123,m122,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k30,k19,k24,down] <;> rfl
    · simp (disch := decide) only [m129,m127,m126,m125,m124,m123,m122,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k30,k19,k24,down] <;> rfl
    · simp (disch := decide) only [m129,m127,m126,m125,m124,m123,m122,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k30,k19,k24,down] <;> rfl
    · simp (disch := decide) only [m129,m127,m126,m125,m124,m123,m122,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k30,k19,k24,down] <;> rfl
    · simp (disch := decide) only [m129,m127,m126,m125,m124,m123,m122,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k30,k19,k24,down] <;> rfl
    · simp (disch := decide) only [m129,m127,m126,m125,m124,m123,m122,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k30,k19,k24,down] <;> rfl

end Libp2p.MplexEmit.RISCV64
