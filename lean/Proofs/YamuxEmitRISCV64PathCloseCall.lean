import Proofs.GSRpcRISCV64Shifts
import Proofs.YamuxEmitRISCV64Words
import Proofs.YamuxEmitRISCV64Branch
noncomputable section
namespace Libp2p.YamuxEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 8500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


open SeenFind (AtByte)
open IdxFind.RISCV64 (reg28 put28)
variable {m n : Machine} {rs : List Record} {z : Spot}

theorem step_closeCall (e : Boundary c p s) (g : Cursor) :
    Progress c p s ⟨.closeCall,g⟩ := by
  intro rs path ok t inv
  obtain ⟨f,agree,pc,sp,cur,ans⟩ := inv
  obtain ⟨k9,k18,k19,k20,k21,k22,k24,k25,k26,ext⟩ := cur
  have l263 : Live c p s t 263 := f.live e pc
  let m263 := t
  have cond : needsClose g ∧ ¬g.room c.q < 12 := ok
  have valid : Ready c.q g := e.valid _ _ path
  have gap : c.actions+c.q.skip+c.q.capacity - c.buffers.pos c.q g = g.room c.q := by
    simp only [Call.buffers,Addresses.pos,Cursor.pos,Cursor.room]; bv_omega
  have src263 : m263.regs.get? .x21 = some (g.flags) := by
    simp (disch := decide) only [m263,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex263 := ShellSize.RISCV64.execute_andi (prepared c.base 263 m263) _ (.Regidx 21) (.Regidx 5) 8 _
    (reg21 _ _ ((prepare_read (by decide)).trans src263)) (put5 _ _)
  let m264 := advanceRegister c.base 263 m263 .x5 (g.flags &&& 8#64)
  obtain ⟨h263,l264⟩ := l263.writeReg (j:=264) e .x5 (g.flags &&& 8#64) rfl (by decide) rfl ex263
  have r263 : Recorded c (event c.base 263) m263 m264 := h263.recorded rfl
  have lhs264 : m264.regs.get? .x5 = some ((g.flags &&& 8#64)) := by
    simp (disch := decide) only [m264,m263,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have br264 := branch264 e l264 lhs264
  dsimp only at br264
  have test264 : ¬((g.flags &&& 8#64) = 0#64) := by simpa [bit] using cond.1.1
  erw [if_neg test264] at br264
  let m265 := proceed c.base 264 m264
  obtain ⟨h264,l265⟩ := l264.fall (j:=265) e rfl br264
  have r264 : Recorded c (event c.base 264) m264 m265 := h264.recorded rfl
  have src265 : m265.regs.get? .x21 = some (g.flags) := by
    simp (disch := decide) only [m265,m264,m263,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex265 := ShellSize.RISCV64.execute_andi (prepared c.base 265 m265) _ (.Regidx 21) (.Regidx 5) 16 _
    (reg21 _ _ ((prepare_read (by decide)).trans src265)) (put5 _ _)
  let m266 := advanceRegister c.base 265 m265 .x5 (g.flags &&& 16#64)
  obtain ⟨h265,l266⟩ := l265.writeReg (j:=266) e .x5 (g.flags &&& 16#64) rfl (by decide) rfl ex265
  have r265 : Recorded c (event c.base 265) m265 m266 := h265.recorded rfl
  have lhs266 : m266.regs.get? .x5 = some ((g.flags &&& 16#64)) := by
    simp (disch := decide) only [m266,m265,m264,m263,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have br266 := branch266 e l266 lhs266
  dsimp only at br266
  have test266 : ¬((g.flags &&& 16#64) ≠ 0#64) := by simpa [bit] using cond.1.2
  erw [if_neg test266] at br266
  let m267 := proceed c.base 266 m266
  obtain ⟨h266,l267⟩ := l266.fall (j:=267) e rfl br266
  have r266 : Recorded c (event c.base 266) m266 m267 := h266.recorded rfl
  have lhs267 : m267.regs.get? .x20 = some ((c.actions+c.q.skip+c.q.capacity)) := by
    simp (disch := decide) only [m267,m266,m265,m264,m263,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have rhs267 : m267.regs.get? .x19 = some ((c.buffers.pos c.q g)) := by
    simp (disch := decide) only [m267,m266,m265,m264,m263,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex267 := Observed.RISCV64.execute_sub (prepared c.base 267 m267) _ (.Regidx 19) (.Regidx 20) (.Regidx 5) _ _
    (reg20 _ _ ((prepare_read (by decide)).trans lhs267)) (reg19 _ _ ((prepare_read (by decide)).trans rhs267)) (put5 _ _)
  let m268 := advanceRegister c.base 267 m267 .x5 ((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g))
  obtain ⟨h267,l268⟩ := l267.writeReg (j:=268) e .x5 ((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g)) rfl (by decide) rfl ex267
  have r267 : Recorded c (event c.base 267) m267 m268 := h267.recorded rfl
  have ex268 := Observed.RISCV64.execute_addi (prepared c.base 268 m268) _ (.Regidx 0) (.Regidx 6) 12 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 268 m268) = .ok 0#64 _ from rfl) (put6 _ _)
  let m269 := advanceRegister c.base 268 m268 .x6 (12#64)
  obtain ⟨h268,l269⟩ := l268.writeReg (j:=269) e .x6 (12#64) rfl (by decide) rfl ex268
  have r268 : Recorded c (event c.base 268) m268 m269 := h268.recorded rfl
  have lhs269 : m269.regs.get? .x5 = some (((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g))) := by
    simp (disch := decide) only [m269,m268,m267,m266,m265,m264,m263,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have rhs269 : m269.regs.get? .x6 = some ((12#64)) := by
    simp (disch := decide) only [m269,m268,m267,m266,m265,m264,m263,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have br269 := branch269 e l269 lhs269 rhs269
  dsimp only at br269
  have test269 : ¬((((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g))).toNat < ((12#64)).toNat) := by rw [gap]; exact cond.2
  erw [if_neg test269] at br269
  let m270 := proceed c.base 269 m269
  obtain ⟨h269,l270⟩ := l269.fall (j:=270) e rfl br269
  have r269 : Recorded c (event c.base 269) m269 m270 := h269.recorded rfl
  have src270 : m270.regs.get? .x19 = some ((c.buffers.pos c.q g)) := by
    simp (disch := decide) only [m270,m269,m268,m267,m266,m265,m264,m263,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex270 := Observed.RISCV64.execute_addi (prepared c.base 270 m270) _ (.Regidx 19) (.Regidx 10) 0 _
    (reg19 _ _ ((prepare_read (by decide)).trans src270)) (put10 _ _)
  let m271 := advanceRegister c.base 270 m270 .x10 ((c.buffers.pos c.q g) + 0#64)
  obtain ⟨h270,l271⟩ := l270.writeReg (j:=271) e .x10 ((c.buffers.pos c.q g) + 0#64) rfl (by decide) rfl ex270
  have r270 : Recorded c (event c.base 270) m270 m271 := h270.recorded rfl
  have ex271 := Observed.RISCV64.execute_addi (prepared c.base 271 m271) _ (.Regidx 0) (.Regidx 11) 1 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 271 m271) = .ok 0#64 _ from rfl) (put11 _ _)
  let m272 := advanceRegister c.base 271 m271 .x11 (1#64)
  obtain ⟨h271,l272⟩ := l271.writeReg (j:=272) e .x11 (1#64) rfl (by decide) rfl ex271
  have r271 : Recorded c (event c.base 271) m271 m272 := h271.recorded rfl
  have ex272 := Observed.RISCV64.execute_addi (prepared c.base 272 m272) _ (.Regidx 0) (.Regidx 12) 4 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 272 m272) = .ok 0#64 _ from rfl) (put12 _ _)
  let m273 := advanceRegister c.base 272 m272 .x12 (4#64)
  obtain ⟨h272,l273⟩ := l272.writeReg (j:=273) e .x12 (4#64) rfl (by decide) rfl ex272
  have r272 : Recorded c (event c.base 272) m272 m273 := h272.recorded rfl
  have src273 : m273.regs.get? .x22 = some (c.q.id) := by
    simp (disch := decide) only [m273,m272,m271,m270,m269,m268,m267,m266,m265,m264,m263,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex273 := Observed.RISCV64.execute_addi (prepared c.base 273 m273) _ (.Regidx 22) (.Regidx 13) 0 _
    (reg22 _ _ ((prepare_read (by decide)).trans src273)) (put13 _ _)
  let m274 := advanceRegister c.base 273 m273 .x13 (c.q.id + 0#64)
  obtain ⟨h273,l274⟩ := l273.writeReg (j:=274) e .x13 (c.q.id + 0#64) rfl (by decide) rfl ex273
  have r273 : Recorded c (event c.base 273) m273 m274 := h273.recorded rfl
  have ex274 := Observed.RISCV64.execute_addi (prepared c.base 274 m274) _ (.Regidx 0) (.Regidx 14) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 274 m274) = .ok 0#64 _ from rfl) (put14 _ _)
  let m275 := advanceRegister c.base 274 m274 .x14 (0#64)
  obtain ⟨h274,l275⟩ := l274.writeReg (j:=275) e .x14 (0#64) rfl (by decide) rfl ex274
  have r274 : Recorded c (event c.base 274) m274 m275 := h274.recorded rfl
  have ptr275 : m275.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m275,m274,m273,m272,m271,m270,m269,m268,m267,m266,m265,m264,m263,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have val275 : m275.regs.get? .x11 = some ((1#64)) := by
    simp (disch := decide) only [m275,m274,m273,m272,m271,m270,m269,m268,m267,m266,m265,m264,m263,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  let m276 := storeAdvanced p c.base 275 m275 (c.frame+112) ((1#64))
  have ok275 : c.writable (c.frame+112) := .inl ⟨112,by decide,by decide,rfl⟩
  obtain ⟨h275,l276⟩ := l275.store (j:=276) (word:=(1#64)) (ptr:=c.frame) (a:=c.frame+112) e
    (.Regidx 11) (.Regidx 2) 112 rfl ok275 (alignWrite e ok275) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr275))
    (reg11 _ _ ((prepare_read (by decide)).trans val275)) rfl
  have r275 : Recorded c (event c.base 275 (some (c.frame+112,8))) m275 m276 := by
    apply h275.recorded
    change event c.base 275 ((m275.regs.get? .x2).map (fun y => (y + (112#64),8))) = _
    rw [ptr275]; rfl
  have prior275 : Delta p c.rest t m275 := (Delta.refl p c.rest t).same rfl
  have delta275 : Delta p c.rest t m276 :=
    (Delta.set e prior275 ok275 (tailWord c 112 (by decide) (by decide)) ((1#64))).same rfl
  have ptr276 : m276.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m276,m275,m274,m273,m272,m271,m270,m269,m268,m267,m266,m265,m264,m263,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have val276 : m276.regs.get? .x12 = some ((4#64)) := by
    simp (disch := decide) only [m276,m275,m274,m273,m272,m271,m270,m269,m268,m267,m266,m265,m264,m263,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  let m277 := storeAdvanced p c.base 276 m276 (c.frame+120) ((4#64))
  have ok276 : c.writable (c.frame+120) := .inl ⟨120,by decide,by decide,rfl⟩
  obtain ⟨h276,l277⟩ := l276.store (j:=277) (word:=(4#64)) (ptr:=c.frame) (a:=c.frame+120) e
    (.Regidx 12) (.Regidx 2) 120 rfl ok276 (alignWrite e ok276) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr276))
    (reg12 _ _ ((prepare_read (by decide)).trans val276)) rfl
  have r276 : Recorded c (event c.base 276 (some (c.frame+120,8))) m276 m277 := by
    apply h276.recorded
    change event c.base 276 ((m276.regs.get? .x2).map (fun y => (y + (120#64),8))) = _
    rw [ptr276]; rfl
  have prior276 : Delta p c.rest t m276 := delta275.same rfl
  have delta276 : Delta p c.rest t m277 :=
    (Delta.set e prior276 ok276 (tailWord c 120 (by decide) (by decide)) ((4#64))).same rfl
  have ptr277 : m277.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m277,m276,m275,m274,m273,m272,m271,m270,m269,m268,m267,m266,m265,m264,m263,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have val277 : m277.regs.get? .x13 = some ((c.q.id + 0#64)) := by
    simp (disch := decide) only [m277,m276,m275,m274,m273,m272,m271,m270,m269,m268,m267,m266,m265,m264,m263,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  let m278 := storeAdvanced p c.base 277 m277 (c.frame+128) ((c.q.id + 0#64))
  have ok277 : c.writable (c.frame+128) := .inl ⟨128,by decide,by decide,rfl⟩
  obtain ⟨h277,l278⟩ := l277.store (j:=278) (word:=(c.q.id + 0#64)) (ptr:=c.frame) (a:=c.frame+128) e
    (.Regidx 13) (.Regidx 2) 128 rfl ok277 (alignWrite e ok277) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr277))
    (reg13 _ _ ((prepare_read (by decide)).trans val277)) rfl
  have r277 : Recorded c (event c.base 277 (some (c.frame+128,8))) m277 m278 := by
    apply h277.recorded
    change event c.base 277 ((m277.regs.get? .x2).map (fun y => (y + (128#64),8))) = _
    rw [ptr277]; rfl
  have prior277 : Delta p c.rest t m277 := delta276.same rfl
  have delta277 : Delta p c.rest t m278 :=
    (Delta.set e prior277 ok277 (tailWord c 128 (by decide) (by decide)) ((c.q.id + 0#64))).same rfl
  have ptr278 : m278.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m278,m277,m276,m275,m274,m273,m272,m271,m270,m269,m268,m267,m266,m265,m264,m263,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have val278 : m278.regs.get? .x14 = some ((0#64)) := by
    simp (disch := decide) only [m278,m277,m276,m275,m274,m273,m272,m271,m270,m269,m268,m267,m266,m265,m264,m263,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  let m279 := storeAdvanced p c.base 278 m278 (c.frame+136) ((0#64))
  have ok278 : c.writable (c.frame+136) := .inl ⟨136,by decide,by decide,rfl⟩
  obtain ⟨h278,l279⟩ := l278.store (j:=279) (word:=(0#64)) (ptr:=c.frame) (a:=c.frame+136) e
    (.Regidx 14) (.Regidx 2) 136 rfl ok278 (alignWrite e ok278) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr278))
    (reg14 _ _ ((prepare_read (by decide)).trans val278)) rfl
  have r278 : Recorded c (event c.base 278 (some (c.frame+136,8))) m278 m279 := by
    apply h278.recorded
    change event c.base 278 ((m278.regs.get? .x2).map (fun y => (y + (136#64),8))) = _
    rw [ptr278]; rfl
  have prior278 : Delta p c.rest t m278 := delta277.same rfl
  have delta278 : Delta p c.rest t m279 :=
    (Delta.set e prior278 ok278 (tailWord c 136 (by decide) (by decide)) ((0#64))).same rfl
  have ptr279 : m279.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m279,m278,m277,m276,m275,m274,m273,m272,m271,m270,m269,m268,m267,m266,m265,m264,m263,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have val279 : m279.regs.get? .x10 = some (((c.buffers.pos c.q g) + 0#64)) := by
    simp (disch := decide) only [m279,m278,m277,m276,m275,m274,m273,m272,m271,m270,m269,m268,m267,m266,m265,m264,m263,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  let m280 := storeAdvanced p c.base 279 m279 (c.frame+160) (((c.buffers.pos c.q g) + 0#64))
  have ok279 : c.writable (c.frame+160) := .inl ⟨160,by decide,by decide,rfl⟩
  obtain ⟨h279,l280⟩ := l279.store (j:=280) (word:=((c.buffers.pos c.q g) + 0#64)) (ptr:=c.frame) (a:=c.frame+160) e
    (.Regidx 10) (.Regidx 2) 160 rfl ok279 (alignWrite e ok279) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr279))
    (reg10 _ _ ((prepare_read (by decide)).trans val279)) rfl
  have r279 : Recorded c (event c.base 279 (some (c.frame+160,8))) m279 m280 := by
    apply h279.recorded
    change event c.base 279 ((m279.regs.get? .x2).map (fun y => (y + (160#64),8))) = _
    rw [ptr279]; rfl
  have prior279 : Delta p c.rest t m279 := delta278.same rfl
  have delta279 : Delta p c.rest t m280 :=
    (Delta.set e prior279 ok279 (tailWord c 160 (by decide) (by decide)) (((c.buffers.pos c.q g) + 0#64))).same rfl
  have src280 : m280.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m280,m279,m278,m277,m276,m275,m274,m273,m272,m271,m270,m269,m268,m267,m266,m265,m264,m263,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex280 := Observed.RISCV64.execute_addi (prepared c.base 280 m280) _ (.Regidx 2) (.Regidx 10) 112 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src280)) (put10 _ _)
  let m281 := advanceRegister c.base 280 m280 .x10 (c.frame + 112#64)
  obtain ⟨h280,l281⟩ := l280.writeReg (j:=281) e .x10 (c.frame + 112#64) rfl (by decide) rfl ex280
  have r280 : Recorded c (event c.base 280) m280 m281 := h280.recorded rfl
  have src281 : m281.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m281,m280,m279,m278,m277,m276,m275,m274,m273,m272,m271,m270,m269,m268,m267,m266,m265,m264,m263,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex281 := Observed.RISCV64.execute_addi (prepared c.base 281 m281) _ (.Regidx 2) (.Regidx 11) 120 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src281)) (put11 _ _)
  let m282 := advanceRegister c.base 281 m281 .x11 (c.frame + 120#64)
  obtain ⟨h281,l282⟩ := l281.writeReg (j:=282) e .x11 (c.frame + 120#64) rfl (by decide) rfl ex281
  have r281 : Recorded c (event c.base 281) m281 m282 := h281.recorded rfl
  have src282 : m282.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m282,m281,m280,m279,m278,m277,m276,m275,m274,m273,m272,m271,m270,m269,m268,m267,m266,m265,m264,m263,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex282 := Observed.RISCV64.execute_addi (prepared c.base 282 m282) _ (.Regidx 2) (.Regidx 12) 128 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src282)) (put12 _ _)
  let m283 := advanceRegister c.base 282 m282 .x12 (c.frame + 128#64)
  obtain ⟨h282,l283⟩ := l282.writeReg (j:=283) e .x12 (c.frame + 128#64) rfl (by decide) rfl ex282
  have r282 : Recorded c (event c.base 282) m282 m283 := h282.recorded rfl
  have src283 : m283.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m283,m282,m281,m280,m279,m278,m277,m276,m275,m274,m273,m272,m271,m270,m269,m268,m267,m266,m265,m264,m263,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex283 := Observed.RISCV64.execute_addi (prepared c.base 283 m283) _ (.Regidx 2) (.Regidx 13) 136 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src283)) (put13 _ _)
  let m284 := advanceRegister c.base 283 m283 .x13 (c.frame + 136#64)
  obtain ⟨h283,l284⟩ := l283.writeReg (j:=284) e .x13 (c.frame + 136#64) rfl (by decide) rfl ex283
  have r283 : Recorded c (event c.base 283) m283 m284 := h283.recorded rfl
  have src284 : m284.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m284,m283,m282,m281,m280,m279,m278,m277,m276,m275,m274,m273,m272,m271,m270,m269,m268,m267,m266,m265,m264,m263,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex284 := Observed.RISCV64.execute_addi (prepared c.base 284 m284) _ (.Regidx 2) (.Regidx 14) 144 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src284)) (put14 _ _)
  let m285 := advanceRegister c.base 284 m284 .x14 (c.frame + 144#64)
  obtain ⟨h284,l285⟩ := l284.writeReg (j:=285) e .x14 (c.frame + 144#64) rfl (by decide) rfl ex284
  have r284 : Recorded c (event c.base 284) m284 m285 := h284.recorded rfl
  let m286 := enterD285 c.base m285
  obtain ⟨h285,st⟩ := transferD285 e l285
  have r285 : Recorded c (event c.base 285) m285 m286 := h285.recorded rfl
  have seg : Segment c.base c.caller t (traceAt c.base c.state c.frame c.request c.actions c.receipt c.q ⟨.closeCall,g⟩) m286 :=
    r263 (r264 (r265 (r266 (r267 (r268 (r269 (r270 (r271 (r272 (r273 (r274 (r275 (r276 (r277 (r278 (r279 (r280 (r281 (r282 (r283 (r284 (r285 (.done _)))))))))))))))))))))))
  have regs : registers c m286 (Edge.dst c.q ⟨.closeCall,g⟩) := by
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,True.intro⟩
    · simp (disch := decide) only [m286,m285,m284,m283,m282,m281,m280,m279,m278,m277,m276,m275,m274,m273,m272,m271,m270,m269,m268,m267,m266,m265,m264,m263,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD285_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m286,m285,m284,m283,m282,m281,m280,m279,m278,m277,m276,m275,m274,m273,m272,m271,m270,m269,m268,m267,m266,m265,m264,m263,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD285_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m286,m285,m284,m283,m282,m281,m280,m279,m278,m277,m276,m275,m274,m273,m272,m271,m270,m269,m268,m267,m266,m265,m264,m263,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD285_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m286,m285,m284,m283,m282,m281,m280,m279,m278,m277,m276,m275,m274,m273,m272,m271,m270,m269,m268,m267,m266,m265,m264,m263,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD285_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m286,m285,m284,m283,m282,m281,m280,m279,m278,m277,m276,m275,m274,m273,m272,m271,m270,m269,m268,m267,m266,m265,m264,m263,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD285_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m286,m285,m284,m283,m282,m281,m280,m279,m278,m277,m276,m275,m274,m273,m272,m271,m270,m269,m268,m267,m266,m265,m264,m263,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD285_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m286,m285,m284,m283,m282,m281,m280,m279,m278,m277,m276,m275,m274,m273,m272,m271,m270,m269,m268,m267,m266,m265,m264,m263,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD285_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m286,m285,m284,m283,m282,m281,m280,m279,m278,m277,m276,m275,m274,m273,m272,m271,m270,m269,m268,m267,m266,m265,m264,m263,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD285_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m286,m285,m284,m283,m282,m281,m280,m279,m278,m277,m276,m275,m274,m273,m272,m271,m270,m269,m268,m267,m266,m265,m264,m263,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD285_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
  have args : Args (c.instanceAt ⟨.closeCall,g⟩ (Job.header (.finish (g.pos c.q)))) m286 := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_,?_,?_⟩
    · change (enterD285 c.base m285).regs.get? .x1 = some (c.base+1144)
      rw [enterD285,read_put_other _ _ _ _ (by decide),read_put,linkD285]
    · change m286.regs.get? .x2 = some (c.frame)
      simp (disch := decide) only [m286,m285,m284,m283,m282,m281,m280,m279,m278,m277,m276,m275,m274,m273,m272,m271,m270,m269,m268,m267,m266,m265,m264,m263,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD285_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Addresses.body,Addresses.pos,Call.buffers] <;> rfl
    · change m286.regs.get? .x10 = some (c.frame+112)
      simp (disch := decide) only [m286,m285,m284,m283,m282,m281,m280,m279,m278,m277,m276,m275,m274,m273,m272,m271,m270,m269,m268,m267,m266,m265,m264,m263,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD285_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Addresses.body,Addresses.pos,Call.buffers] <;> rfl
    · change m286.regs.get? .x11 = some (c.frame+112+8)
      rw [BitVec.add_assoc]
      simp (disch := decide) only [m286,m285,m284,m283,m282,m281,m280,m279,m278,m277,m276,m275,m274,m273,m272,m271,m270,m269,m268,m267,m266,m265,m264,m263,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD285_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Addresses.body,Addresses.pos,Call.buffers] <;> rfl
    · change m286.regs.get? .x12 = some (c.frame+112+16)
      rw [BitVec.add_assoc]
      simp (disch := decide) only [m286,m285,m284,m283,m282,m281,m280,m279,m278,m277,m276,m275,m274,m273,m272,m271,m270,m269,m268,m267,m266,m265,m264,m263,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD285_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Addresses.body,Addresses.pos,Call.buffers] <;> rfl
    · intro recVal _
      constructor
      · change m286.regs.get? .x13 = some (c.frame+112+24)
        rw [BitVec.add_assoc]
        simp (disch := decide) only [m286,m285,m284,m283,m282,m281,m280,m279,m278,m277,m276,m275,m274,m273,m272,m271,m270,m269,m268,m267,m266,m265,m264,m263,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD285_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
      · change m286.regs.get? .x14 = some (c.frame+112+32)
        rw [BitVec.add_assoc]
        simp (disch := decide) only [m286,m285,m284,m283,m282,m281,m280,m279,m278,m277,m276,m275,m274,m273,m272,m271,m270,m269,m268,m267,m266,m265,m264,m263,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD285_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have back112 : loadWord p m286 (c.frame+112) = (1#64) := by
    erw [sameRead p (show m286.mem = (storeWord p m279 (c.frame+160) (((c.buffers.pos c.q g) + 0#64))).mem from rfl),stackAfter e _ _ ok279 112 160 (by decide) (by decide) rfl]
    erw [sameRead p (show m279.mem = (storeWord p m278 (c.frame+136) ((0#64))).mem from rfl),stackAfter e _ _ ok278 112 136 (by decide) (by decide) rfl]
    erw [sameRead p (show m278.mem = (storeWord p m277 (c.frame+128) ((c.q.id + 0#64))).mem from rfl),stackAfter e _ _ ok277 112 128 (by decide) (by decide) rfl]
    erw [sameRead p (show m277.mem = (storeWord p m276 (c.frame+120) ((4#64))).mem from rfl),stackAfter e _ _ ok276 112 120 (by decide) (by decide) rfl]
    rw [sameRead p (show m276.mem = (storeWord p m275 (c.frame+112) ((1#64))).mem from rfl)]
    exact latest e m275 ok275 ((1#64))
  have back120 : loadWord p m286 (c.frame+120) = (4#64) := by
    erw [sameRead p (show m286.mem = (storeWord p m279 (c.frame+160) (((c.buffers.pos c.q g) + 0#64))).mem from rfl),stackAfter e _ _ ok279 120 160 (by decide) (by decide) rfl]
    erw [sameRead p (show m279.mem = (storeWord p m278 (c.frame+136) ((0#64))).mem from rfl),stackAfter e _ _ ok278 120 136 (by decide) (by decide) rfl]
    erw [sameRead p (show m278.mem = (storeWord p m277 (c.frame+128) ((c.q.id + 0#64))).mem from rfl),stackAfter e _ _ ok277 120 128 (by decide) (by decide) rfl]
    rw [sameRead p (show m277.mem = (storeWord p m276 (c.frame+120) ((4#64))).mem from rfl)]
    exact latest e m276 ok276 ((4#64))
  have back128 : loadWord p m286 (c.frame+128) = (c.q.id + 0#64) := by
    erw [sameRead p (show m286.mem = (storeWord p m279 (c.frame+160) (((c.buffers.pos c.q g) + 0#64))).mem from rfl),stackAfter e _ _ ok279 128 160 (by decide) (by decide) rfl]
    erw [sameRead p (show m279.mem = (storeWord p m278 (c.frame+136) ((0#64))).mem from rfl),stackAfter e _ _ ok278 128 136 (by decide) (by decide) rfl]
    rw [sameRead p (show m278.mem = (storeWord p m277 (c.frame+128) ((c.q.id + 0#64))).mem from rfl)]
    exact latest e m277 ok277 ((c.q.id + 0#64))
  have back136 : loadWord p m286 (c.frame+136) = (0#64) := by
    erw [sameRead p (show m286.mem = (storeWord p m279 (c.frame+160) (((c.buffers.pos c.q g) + 0#64))).mem from rfl),stackAfter e _ _ ok279 136 160 (by decide) (by decide) rfl]
    rw [sameRead p (show m279.mem = (storeWord p m278 (c.frame+136) ((0#64))).mem from rfl)]
    exact latest e m278 ok278 ((0#64))
  have back160 : loadWord p m286 (c.frame+160) = ((c.buffers.pos c.q g) + 0#64) := by
    rw [sameRead p (show m286.mem = (storeWord p m279 (c.frame+160) (((c.buffers.pos c.q g) + 0#64))).mem from rfl)]
    exact latest e m279 ok279 (((c.buffers.pos c.q g) + 0#64))
  have pack : packed (c.instanceAt ⟨.closeCall,g⟩ (Job.header (.finish (g.pos c.q)))) (loadWord p m286) c.buffers.args := by
    have arg : c.buffers.args = c.frame+112 := rfl
    simp only [packed,Call.instanceAt,context,arg,BitVec.add_assoc,
      show (112 : Word)+8 = 120 by decide,show (112 : Word)+16 = 128 by decide,
      show (112 : Word)+24 = 136 by decide]
    rw [back112,back120,back128,back136]
    simp [Record.header,opening,grant,writing]
  have frameOut : Frame c p s m286 := f.more e st (delta279.same rfl)
  have same : Agree p c.scratch (beforeCall c p s rs ⟨.closeCall,g⟩) m286 := by
    rw [modelCall]
    exact Delta.same (P:=c.scratch) (((((agree.localStore (localWord e 112 (by decide) (by decide)) ((1#64))).localStore (localWord e 120 (by decide) (by decide)) ((4#64))).localStore (localWord e 128 (by decide) (by decide)) ((c.q.id + 0#64))).localStore (localWord e 136 (by decide) (by decide)) ((0#64))).localStore (localWord e 160 (by decide) (by decide)) (((c.buffers.pos c.q g) + 0#64))) rfl
  have pos : ∀ r, (Job.header (.finish (g.pos c.q))) = .header r → loadWord p m286 (c.buffers.args+48) = c.buffers.pos c.q g := by
    intro r eq
    simpa [Call.buffers,BitVec.add_assoc] using back160
  obtain ⟨u,call,next⟩ := continueCall e path ok (j:=(Job.header (.finish (g.pos c.q)))) rfl frameOut regs args pack pos same
  exact ⟨u,⟨m286,seg,call⟩,next⟩

end Libp2p.YamuxEmit.RISCV64
