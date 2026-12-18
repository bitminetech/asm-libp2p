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

theorem step_writeCall (e : Boundary c p s) (g : Cursor) (h : Chunk) (xs : List Chunk) :
    Progress c p s ⟨.writeCall h xs,g⟩ := by
  intro rs path ok t inv
  obtain ⟨f,agree,pc,sp,cur,ans⟩ := inv
  obtain ⟨k9,k18,k19,k20,k21,k22,k24,k25,k26,ext⟩ := cur
  have l214 : Live c p s t 214 := f.live e pc
  let m214 := t
  have queue : g.queue = h::xs := ok.1
  have cond : g.credit ≠ 0 ∧ ¬g.room c.q < 13 := ok.2
  have valid : Ready c.q g := e.valid _ _ path
  have gap : c.actions+c.q.skip+c.q.capacity - c.buffers.pos c.q g = g.room c.q := by
    simp only [Call.buffers,Addresses.pos,Cursor.pos,Cursor.room]; bv_omega
  have ptr214 : m214.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m214,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ok214 : c.readable (c.frame+120) 8 := .inl ⟨rfl,.inl (.inl ⟨120,by decide,by decide,rfl⟩)⟩
  have read214 : loadWord p m214 (c.frame+120) = ChunkTake.count (take c.q g h) := by
    change loadWord p t (c.frame+112+8) = ChunkTake.count (take c.q g h) at ans
    rw [BitVec.add_assoc] at ans
    exact ans
  let m215 := advanceRegister c.base 214 m214 .x10 (ChunkTake.count (take c.q g h))
  obtain ⟨h214,l215⟩ := l214.load (j:=215) (ptr:=c.frame) (a:=c.frame+120) (word:=ChunkTake.count (take c.q g h)) e
    (.Regidx 2) (.Regidx 10) 120 .x10 id rfl ok214 (alignRead e ok214) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr214))
    read214 put10 rfl (by decide) rfl
  have r214 : Recorded c (event c.base 214 (some (c.frame+120,8))) m214 m215 := by
    apply h214.recorded
    change event c.base 214 ((m214.regs.get? .x2).map (fun y => (y + (120#64),8))) = _
    rw [ptr214]; rfl
  have src215 : m215.regs.get? .x10 = some ((ChunkTake.count (take c.q g h))) := by
    simp (disch := decide) only [m215,m214,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex215 := Observed.RISCV64.execute_addi (prepared c.base 215 m215) _ (.Regidx 10) (.Regidx 23) 0 _
    (reg10 _ _ ((prepare_read (by decide)).trans src215)) (put23 _ _)
  let m216 := advanceRegister c.base 215 m215 .x23 ((ChunkTake.count (take c.q g h)) + 0#64)
  obtain ⟨h215,l216⟩ := l215.writeReg (j:=216) e .x23 ((ChunkTake.count (take c.q g h)) + 0#64) rfl (by decide) rfl ex215
  have r215 : Recorded c (event c.base 215) m215 m216 := h215.recorded rfl
  have src216 : m216.regs.get? .x10 = some ((ChunkTake.count (take c.q g h))) := by
    simp (disch := decide) only [m216,m215,m214,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex216 := Observed.RISCV64.execute_addi (prepared c.base 216 m216) _ (.Regidx 10) (.Regidx 14) 0 _
    (reg10 _ _ ((prepare_read (by decide)).trans src216)) (put14 _ _)
  let m217 := advanceRegister c.base 216 m216 .x14 ((ChunkTake.count (take c.q g h)) + 0#64)
  obtain ⟨h216,l217⟩ := l216.writeReg (j:=217) e .x14 ((ChunkTake.count (take c.q g h)) + 0#64) rfl (by decide) rfl ex216
  have r216 : Recorded c (event c.base 216) m216 m217 := h216.recorded rfl
  have src217 : m217.regs.get? .x19 = some ((c.buffers.pos c.q g)) := by
    simp (disch := decide) only [m217,m216,m215,m214,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex217 := Observed.RISCV64.execute_addi (prepared c.base 217 m217) _ (.Regidx 19) (.Regidx 10) 0 _
    (reg19 _ _ ((prepare_read (by decide)).trans src217)) (put10 _ _)
  let m218 := advanceRegister c.base 217 m217 .x10 ((c.buffers.pos c.q g) + 0#64)
  obtain ⟨h217,l218⟩ := l217.writeReg (j:=218) e .x10 ((c.buffers.pos c.q g) + 0#64) rfl (by decide) rfl ex217
  have r217 : Recorded c (event c.base 217) m217 m218 := h217.recorded rfl
  have ex218 := Observed.RISCV64.execute_addi (prepared c.base 218 m218) _ (.Regidx 0) (.Regidx 11) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 218 m218) = .ok 0#64 _ from rfl) (put11 _ _)
  let m219 := advanceRegister c.base 218 m218 .x11 (0#64)
  obtain ⟨h218,l219⟩ := l218.writeReg (j:=219) e .x11 (0#64) rfl (by decide) rfl ex218
  have r218 : Recorded c (event c.base 218) m218 m219 := h218.recorded rfl
  have ex219 := Observed.RISCV64.execute_addi (prepared c.base 219 m219) _ (.Regidx 0) (.Regidx 12) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 219 m219) = .ok 0#64 _ from rfl) (put12 _ _)
  let m220 := advanceRegister c.base 219 m219 .x12 (0#64)
  obtain ⟨h219,l220⟩ := l219.writeReg (j:=220) e .x12 (0#64) rfl (by decide) rfl ex219
  have r219 : Recorded c (event c.base 219) m219 m220 := h219.recorded rfl
  have src220 : m220.regs.get? .x22 = some (c.q.id) := by
    simp (disch := decide) only [m220,m219,m218,m217,m216,m215,m214,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex220 := Observed.RISCV64.execute_addi (prepared c.base 220 m220) _ (.Regidx 22) (.Regidx 13) 0 _
    (reg22 _ _ ((prepare_read (by decide)).trans src220)) (put13 _ _)
  let m221 := advanceRegister c.base 220 m220 .x13 (c.q.id + 0#64)
  obtain ⟨h220,l221⟩ := l220.writeReg (j:=221) e .x13 (c.q.id + 0#64) rfl (by decide) rfl ex220
  have r220 : Recorded c (event c.base 220) m220 m221 := h220.recorded rfl
  have ptr221 : m221.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m221,m220,m219,m218,m217,m216,m215,m214,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have val221 : m221.regs.get? .x11 = some ((0#64)) := by
    simp (disch := decide) only [m221,m220,m219,m218,m217,m216,m215,m214,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  let m222 := storeAdvanced p c.base 221 m221 (c.frame+112) ((0#64))
  have ok221 : c.writable (c.frame+112) := .inl ⟨112,by decide,by decide,rfl⟩
  obtain ⟨h221,l222⟩ := l221.store (j:=222) (word:=(0#64)) (ptr:=c.frame) (a:=c.frame+112) e
    (.Regidx 11) (.Regidx 2) 112 rfl ok221 (alignWrite e ok221) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr221))
    (reg11 _ _ ((prepare_read (by decide)).trans val221)) rfl
  have r221 : Recorded c (event c.base 221 (some (c.frame+112,8))) m221 m222 := by
    apply h221.recorded
    change event c.base 221 ((m221.regs.get? .x2).map (fun y => (y + (112#64),8))) = _
    rw [ptr221]; rfl
  have prior221 : Delta p c.rest t m221 := (Delta.refl p c.rest t).same rfl
  have delta221 : Delta p c.rest t m222 :=
    (Delta.set e prior221 ok221 (tailWord c 112 (by decide) (by decide)) ((0#64))).same rfl
  have ptr222 : m222.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m222,m221,m220,m219,m218,m217,m216,m215,m214,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have val222 : m222.regs.get? .x12 = some ((0#64)) := by
    simp (disch := decide) only [m222,m221,m220,m219,m218,m217,m216,m215,m214,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  let m223 := storeAdvanced p c.base 222 m222 (c.frame+120) ((0#64))
  have ok222 : c.writable (c.frame+120) := .inl ⟨120,by decide,by decide,rfl⟩
  obtain ⟨h222,l223⟩ := l222.store (j:=223) (word:=(0#64)) (ptr:=c.frame) (a:=c.frame+120) e
    (.Regidx 12) (.Regidx 2) 120 rfl ok222 (alignWrite e ok222) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr222))
    (reg12 _ _ ((prepare_read (by decide)).trans val222)) rfl
  have r222 : Recorded c (event c.base 222 (some (c.frame+120,8))) m222 m223 := by
    apply h222.recorded
    change event c.base 222 ((m222.regs.get? .x2).map (fun y => (y + (120#64),8))) = _
    rw [ptr222]; rfl
  have prior222 : Delta p c.rest t m222 := delta221.same rfl
  have delta222 : Delta p c.rest t m223 :=
    (Delta.set e prior222 ok222 (tailWord c 120 (by decide) (by decide)) ((0#64))).same rfl
  have ptr223 : m223.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m223,m222,m221,m220,m219,m218,m217,m216,m215,m214,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have val223 : m223.regs.get? .x13 = some ((c.q.id + 0#64)) := by
    simp (disch := decide) only [m223,m222,m221,m220,m219,m218,m217,m216,m215,m214,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  let m224 := storeAdvanced p c.base 223 m223 (c.frame+128) ((c.q.id + 0#64))
  have ok223 : c.writable (c.frame+128) := .inl ⟨128,by decide,by decide,rfl⟩
  obtain ⟨h223,l224⟩ := l223.store (j:=224) (word:=(c.q.id + 0#64)) (ptr:=c.frame) (a:=c.frame+128) e
    (.Regidx 13) (.Regidx 2) 128 rfl ok223 (alignWrite e ok223) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr223))
    (reg13 _ _ ((prepare_read (by decide)).trans val223)) rfl
  have r223 : Recorded c (event c.base 223 (some (c.frame+128,8))) m223 m224 := by
    apply h223.recorded
    change event c.base 223 ((m223.regs.get? .x2).map (fun y => (y + (128#64),8))) = _
    rw [ptr223]; rfl
  have prior223 : Delta p c.rest t m223 := delta222.same rfl
  have delta223 : Delta p c.rest t m224 :=
    (Delta.set e prior223 ok223 (tailWord c 128 (by decide) (by decide)) ((c.q.id + 0#64))).same rfl
  have ptr224 : m224.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m224,m223,m222,m221,m220,m219,m218,m217,m216,m215,m214,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have val224 : m224.regs.get? .x14 = some (((ChunkTake.count (take c.q g h)) + 0#64)) := by
    simp (disch := decide) only [m224,m223,m222,m221,m220,m219,m218,m217,m216,m215,m214,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  let m225 := storeAdvanced p c.base 224 m224 (c.frame+136) (((ChunkTake.count (take c.q g h)) + 0#64))
  have ok224 : c.writable (c.frame+136) := .inl ⟨136,by decide,by decide,rfl⟩
  obtain ⟨h224,l225⟩ := l224.store (j:=225) (word:=((ChunkTake.count (take c.q g h)) + 0#64)) (ptr:=c.frame) (a:=c.frame+136) e
    (.Regidx 14) (.Regidx 2) 136 rfl ok224 (alignWrite e ok224) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr224))
    (reg14 _ _ ((prepare_read (by decide)).trans val224)) rfl
  have r224 : Recorded c (event c.base 224 (some (c.frame+136,8))) m224 m225 := by
    apply h224.recorded
    change event c.base 224 ((m224.regs.get? .x2).map (fun y => (y + (136#64),8))) = _
    rw [ptr224]; rfl
  have prior224 : Delta p c.rest t m224 := delta223.same rfl
  have delta224 : Delta p c.rest t m225 :=
    (Delta.set e prior224 ok224 (tailWord c 136 (by decide) (by decide)) (((ChunkTake.count (take c.q g h)) + 0#64))).same rfl
  have ptr225 : m225.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m225,m224,m223,m222,m221,m220,m219,m218,m217,m216,m215,m214,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have val225 : m225.regs.get? .x10 = some (((c.buffers.pos c.q g) + 0#64)) := by
    simp (disch := decide) only [m225,m224,m223,m222,m221,m220,m219,m218,m217,m216,m215,m214,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  let m226 := storeAdvanced p c.base 225 m225 (c.frame+160) (((c.buffers.pos c.q g) + 0#64))
  have ok225 : c.writable (c.frame+160) := .inl ⟨160,by decide,by decide,rfl⟩
  obtain ⟨h225,l226⟩ := l225.store (j:=226) (word:=((c.buffers.pos c.q g) + 0#64)) (ptr:=c.frame) (a:=c.frame+160) e
    (.Regidx 10) (.Regidx 2) 160 rfl ok225 (alignWrite e ok225) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr225))
    (reg10 _ _ ((prepare_read (by decide)).trans val225)) rfl
  have r225 : Recorded c (event c.base 225 (some (c.frame+160,8))) m225 m226 := by
    apply h225.recorded
    change event c.base 225 ((m225.regs.get? .x2).map (fun y => (y + (160#64),8))) = _
    rw [ptr225]; rfl
  have prior225 : Delta p c.rest t m225 := delta224.same rfl
  have delta225 : Delta p c.rest t m226 :=
    (Delta.set e prior225 ok225 (tailWord c 160 (by decide) (by decide)) (((c.buffers.pos c.q g) + 0#64))).same rfl
  have src226 : m226.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m226,m225,m224,m223,m222,m221,m220,m219,m218,m217,m216,m215,m214,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex226 := Observed.RISCV64.execute_addi (prepared c.base 226 m226) _ (.Regidx 2) (.Regidx 10) 112 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src226)) (put10 _ _)
  let m227 := advanceRegister c.base 226 m226 .x10 (c.frame + 112#64)
  obtain ⟨h226,l227⟩ := l226.writeReg (j:=227) e .x10 (c.frame + 112#64) rfl (by decide) rfl ex226
  have r226 : Recorded c (event c.base 226) m226 m227 := h226.recorded rfl
  have src227 : m227.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m227,m226,m225,m224,m223,m222,m221,m220,m219,m218,m217,m216,m215,m214,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex227 := Observed.RISCV64.execute_addi (prepared c.base 227 m227) _ (.Regidx 2) (.Regidx 11) 120 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src227)) (put11 _ _)
  let m228 := advanceRegister c.base 227 m227 .x11 (c.frame + 120#64)
  obtain ⟨h227,l228⟩ := l227.writeReg (j:=228) e .x11 (c.frame + 120#64) rfl (by decide) rfl ex227
  have r227 : Recorded c (event c.base 227) m227 m228 := h227.recorded rfl
  have src228 : m228.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m228,m227,m226,m225,m224,m223,m222,m221,m220,m219,m218,m217,m216,m215,m214,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex228 := Observed.RISCV64.execute_addi (prepared c.base 228 m228) _ (.Regidx 2) (.Regidx 12) 128 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src228)) (put12 _ _)
  let m229 := advanceRegister c.base 228 m228 .x12 (c.frame + 128#64)
  obtain ⟨h228,l229⟩ := l228.writeReg (j:=229) e .x12 (c.frame + 128#64) rfl (by decide) rfl ex228
  have r228 : Recorded c (event c.base 228) m228 m229 := h228.recorded rfl
  have src229 : m229.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m229,m228,m227,m226,m225,m224,m223,m222,m221,m220,m219,m218,m217,m216,m215,m214,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex229 := Observed.RISCV64.execute_addi (prepared c.base 229 m229) _ (.Regidx 2) (.Regidx 13) 136 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src229)) (put13 _ _)
  let m230 := advanceRegister c.base 229 m229 .x13 (c.frame + 136#64)
  obtain ⟨h229,l230⟩ := l229.writeReg (j:=230) e .x13 (c.frame + 136#64) rfl (by decide) rfl ex229
  have r229 : Recorded c (event c.base 229) m229 m230 := h229.recorded rfl
  have src230 : m230.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m230,m229,m228,m227,m226,m225,m224,m223,m222,m221,m220,m219,m218,m217,m216,m215,m214,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex230 := Observed.RISCV64.execute_addi (prepared c.base 230 m230) _ (.Regidx 2) (.Regidx 14) 144 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src230)) (put14 _ _)
  let m231 := advanceRegister c.base 230 m230 .x14 (c.frame + 144#64)
  obtain ⟨h230,l231⟩ := l230.writeReg (j:=231) e .x14 (c.frame + 144#64) rfl (by decide) rfl ex230
  have r230 : Recorded c (event c.base 230) m230 m231 := h230.recorded rfl
  let m232 := enterD231 c.base m231
  obtain ⟨h231,st⟩ := transferD231 e l231
  have r231 : Recorded c (event c.base 231) m231 m232 := h231.recorded rfl
  have seg : Segment c.base c.caller t (traceAt c.base c.state c.frame c.request c.actions c.receipt c.q ⟨.writeCall h xs,g⟩) m232 :=
    r214 (r215 (r216 (r217 (r218 (r219 (r220 (r221 (r222 (r223 (r224 (r225 (r226 (r227 (r228 (r229 (r230 (r231 (.done _))))))))))))))))))
  have regs : registers c m232 (Edge.dst c.q ⟨.writeCall h xs,g⟩) := by
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
    · simp (disch := decide) only [m232,m231,m230,m229,m228,m227,m226,m225,m224,m223,m222,m221,m220,m219,m218,m217,m216,m215,m214,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD231_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m232,m231,m230,m229,m228,m227,m226,m225,m224,m223,m222,m221,m220,m219,m218,m217,m216,m215,m214,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD231_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m232,m231,m230,m229,m228,m227,m226,m225,m224,m223,m222,m221,m220,m219,m218,m217,m216,m215,m214,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD231_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m232,m231,m230,m229,m228,m227,m226,m225,m224,m223,m222,m221,m220,m219,m218,m217,m216,m215,m214,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD231_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m232,m231,m230,m229,m228,m227,m226,m225,m224,m223,m222,m221,m220,m219,m218,m217,m216,m215,m214,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD231_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m232,m231,m230,m229,m228,m227,m226,m225,m224,m223,m222,m221,m220,m219,m218,m217,m216,m215,m214,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD231_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m232,m231,m230,m229,m228,m227,m226,m225,m224,m223,m222,m221,m220,m219,m218,m217,m216,m215,m214,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD231_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m232,m231,m230,m229,m228,m227,m226,m225,m224,m223,m222,m221,m220,m219,m218,m217,m216,m215,m214,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD231_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m232,m231,m230,m229,m228,m227,m226,m225,m224,m223,m222,m221,m220,m219,m218,m217,m216,m215,m214,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD231_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m232,m231,m230,m229,m228,m227,m226,m225,m224,m223,m222,m221,m220,m219,m218,m217,m216,m215,m214,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD231_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
  have args : Args (c.instanceAt ⟨.writeCall h xs,g⟩ (Job.header (writing c.q g h))) m232 := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_,?_,?_⟩
    · change (enterD231 c.base m231).regs.get? .x1 = some (c.base+928)
      rw [enterD231,read_put_other _ _ _ _ (by decide),read_put,linkD231]
    · change m232.regs.get? .x2 = some (c.frame)
      simp (disch := decide) only [m232,m231,m230,m229,m228,m227,m226,m225,m224,m223,m222,m221,m220,m219,m218,m217,m216,m215,m214,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD231_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Addresses.body,Addresses.pos,Call.buffers] <;> rfl
    · change m232.regs.get? .x10 = some (c.frame+112)
      simp (disch := decide) only [m232,m231,m230,m229,m228,m227,m226,m225,m224,m223,m222,m221,m220,m219,m218,m217,m216,m215,m214,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD231_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Addresses.body,Addresses.pos,Call.buffers] <;> rfl
    · change m232.regs.get? .x11 = some (c.frame+112+8)
      rw [BitVec.add_assoc]
      simp (disch := decide) only [m232,m231,m230,m229,m228,m227,m226,m225,m224,m223,m222,m221,m220,m219,m218,m217,m216,m215,m214,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD231_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Addresses.body,Addresses.pos,Call.buffers] <;> rfl
    · change m232.regs.get? .x12 = some (c.frame+112+16)
      rw [BitVec.add_assoc]
      simp (disch := decide) only [m232,m231,m230,m229,m228,m227,m226,m225,m224,m223,m222,m221,m220,m219,m218,m217,m216,m215,m214,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD231_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Addresses.body,Addresses.pos,Call.buffers] <;> rfl
    · intro recVal _
      constructor
      · change m232.regs.get? .x13 = some (c.frame+112+24)
        rw [BitVec.add_assoc]
        simp (disch := decide) only [m232,m231,m230,m229,m228,m227,m226,m225,m224,m223,m222,m221,m220,m219,m218,m217,m216,m215,m214,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD231_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
      · change m232.regs.get? .x14 = some (c.frame+112+32)
        rw [BitVec.add_assoc]
        simp (disch := decide) only [m232,m231,m230,m229,m228,m227,m226,m225,m224,m223,m222,m221,m220,m219,m218,m217,m216,m215,m214,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD231_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have back112 : loadWord p m232 (c.frame+112) = (0#64) := by
    erw [sameRead p (show m232.mem = (storeWord p m225 (c.frame+160) (((c.buffers.pos c.q g) + 0#64))).mem from rfl),stackAfter e _ _ ok225 112 160 (by decide) (by decide) rfl]
    erw [sameRead p (show m225.mem = (storeWord p m224 (c.frame+136) (((ChunkTake.count (take c.q g h)) + 0#64))).mem from rfl),stackAfter e _ _ ok224 112 136 (by decide) (by decide) rfl]
    erw [sameRead p (show m224.mem = (storeWord p m223 (c.frame+128) ((c.q.id + 0#64))).mem from rfl),stackAfter e _ _ ok223 112 128 (by decide) (by decide) rfl]
    erw [sameRead p (show m223.mem = (storeWord p m222 (c.frame+120) ((0#64))).mem from rfl),stackAfter e _ _ ok222 112 120 (by decide) (by decide) rfl]
    rw [sameRead p (show m222.mem = (storeWord p m221 (c.frame+112) ((0#64))).mem from rfl)]
    exact latest e m221 ok221 ((0#64))
  have back120 : loadWord p m232 (c.frame+120) = (0#64) := by
    erw [sameRead p (show m232.mem = (storeWord p m225 (c.frame+160) (((c.buffers.pos c.q g) + 0#64))).mem from rfl),stackAfter e _ _ ok225 120 160 (by decide) (by decide) rfl]
    erw [sameRead p (show m225.mem = (storeWord p m224 (c.frame+136) (((ChunkTake.count (take c.q g h)) + 0#64))).mem from rfl),stackAfter e _ _ ok224 120 136 (by decide) (by decide) rfl]
    erw [sameRead p (show m224.mem = (storeWord p m223 (c.frame+128) ((c.q.id + 0#64))).mem from rfl),stackAfter e _ _ ok223 120 128 (by decide) (by decide) rfl]
    rw [sameRead p (show m223.mem = (storeWord p m222 (c.frame+120) ((0#64))).mem from rfl)]
    exact latest e m222 ok222 ((0#64))
  have back128 : loadWord p m232 (c.frame+128) = (c.q.id + 0#64) := by
    erw [sameRead p (show m232.mem = (storeWord p m225 (c.frame+160) (((c.buffers.pos c.q g) + 0#64))).mem from rfl),stackAfter e _ _ ok225 128 160 (by decide) (by decide) rfl]
    erw [sameRead p (show m225.mem = (storeWord p m224 (c.frame+136) (((ChunkTake.count (take c.q g h)) + 0#64))).mem from rfl),stackAfter e _ _ ok224 128 136 (by decide) (by decide) rfl]
    rw [sameRead p (show m224.mem = (storeWord p m223 (c.frame+128) ((c.q.id + 0#64))).mem from rfl)]
    exact latest e m223 ok223 ((c.q.id + 0#64))
  have back136 : loadWord p m232 (c.frame+136) = ((ChunkTake.count (take c.q g h)) + 0#64) := by
    erw [sameRead p (show m232.mem = (storeWord p m225 (c.frame+160) (((c.buffers.pos c.q g) + 0#64))).mem from rfl),stackAfter e _ _ ok225 136 160 (by decide) (by decide) rfl]
    rw [sameRead p (show m225.mem = (storeWord p m224 (c.frame+136) (((ChunkTake.count (take c.q g h)) + 0#64))).mem from rfl)]
    exact latest e m224 ok224 (((ChunkTake.count (take c.q g h)) + 0#64))
  have back160 : loadWord p m232 (c.frame+160) = ((c.buffers.pos c.q g) + 0#64) := by
    rw [sameRead p (show m232.mem = (storeWord p m225 (c.frame+160) (((c.buffers.pos c.q g) + 0#64))).mem from rfl)]
    exact latest e m225 ok225 (((c.buffers.pos c.q g) + 0#64))
  have pack : packed (c.instanceAt ⟨.writeCall h xs,g⟩ (Job.header (writing c.q g h))) (loadWord p m232) c.buffers.args := by
    have arg : c.buffers.args = c.frame+112 := rfl
    simp only [packed,Call.instanceAt,context,arg,BitVec.add_assoc,
      show (112 : Word)+8 = 120 by decide,show (112 : Word)+16 = 128 by decide,
      show (112 : Word)+24 = 136 by decide]
    rw [back112,back120,back128,back136]
    simp [Record.header,opening,grant,writing]
  have frameOut : Frame c p s m232 := f.more e st (delta225.same rfl)
  have same : Agree p c.scratch (beforeCall c p s rs ⟨.writeCall h xs,g⟩) m232 := by
    rw [modelCall]
    exact Delta.same (P:=c.scratch) (((((agree.localStore (localWord e 112 (by decide) (by decide)) ((0#64))).localStore (localWord e 120 (by decide) (by decide)) ((0#64))).localStore (localWord e 128 (by decide) (by decide)) ((c.q.id + 0#64))).localStore (localWord e 136 (by decide) (by decide)) (((ChunkTake.count (take c.q g h)) + 0#64))).localStore (localWord e 160 (by decide) (by decide)) (((c.buffers.pos c.q g) + 0#64))) rfl
  have pos : ∀ r, (Job.header (writing c.q g h)) = .header r → loadWord p m232 (c.buffers.args+48) = c.buffers.pos c.q g := by
    intro r eq
    simpa [Call.buffers,BitVec.add_assoc] using back160
  obtain ⟨u,call,next⟩ := continueCall e path ok (j:=(Job.header (writing c.q g h))) rfl frameOut regs args pack pos same
  exact ⟨u,⟨m232,seg,call⟩,next⟩

end Libp2p.YamuxEmit.RISCV64
