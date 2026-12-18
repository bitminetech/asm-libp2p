import Proofs.MplexEmitRISCV64Copy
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

def beforeWire (c : Call) (g : Cursor) (h : Header) (loc : Fin 168) (t : Machine) :=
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
  t.regs.get? .x24 = some (h.length)

theorem loadKey (e : Boundary c p s) (g : Cursor) (h : Header)
    (len0 : Nat) (f : Frame c p s t)
    (atLoop : beforeWire c g h 96 t)
    (saved : loadWord p t (c.frame+208) = c.buffers.pos c.q g)
    (count : loadWord p t (c.frame+160) = word len0) :
    ∃ u, Segment c.base c.caller t (block c.base c.state c.frame c.request c.actions c.receipt c.q g 0 0 [96, 97, 98]) u ∧ u.mem = t.mem ∧ Frame c p s u ∧
      atKey c g h 99 (c.frame+168) (c.buffers.pos c.q g) len0 u := by
  obtain ⟨pc,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24⟩ := atLoop
  have l96 : Live c p s t 96 := f.live e pc
  let m96 := t
  have ptr96 : m96.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m96,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24] <;> rfl
  have ok96 : c.readable (c.frame+208) 8 := .inl ⟨rfl,.inl (.inl ⟨208,by decide,by decide,rfl⟩)⟩
  have read96 : loadWord p m96 (c.frame+208) = (c.buffers.pos c.q g) := by
    exact saved
  let m97 := advanceRegister c.base 96 m96 .x10 ((c.buffers.pos c.q g))
  obtain ⟨h96,l97⟩ := l96.load (j:=97) (ptr:=c.frame) (a:=c.frame+208) (word:=(c.buffers.pos c.q g)) e
    (.Regidx 2) (.Regidx 10) 208 .x10 id rfl ok96 (alignRead e ok96) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr96))
    read96 put10 rfl (by decide) rfl
  have r96 : Recorded c (event c.base 96 (some (c.frame+208,8))) m96 m97 := by
    apply h96.recorded
    change event c.base 96 ((m96.regs.get? .x2).map (fun y => (y + (208#64),8))) = _
    rw [ptr96]; rfl
  have ptr97 : m97.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m97,m96,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24] <;> rfl
  have ok97 : c.readable (c.frame+160) 8 := .inl ⟨rfl,.inl (.inl ⟨160,by decide,by decide,rfl⟩)⟩
  have read97 : loadWord p m97 (c.frame+160) = (word len0) := by
    exact count
  let m98 := advanceRegister c.base 97 m97 .x11 ((word len0))
  obtain ⟨h97,l98⟩ := l97.load (j:=98) (ptr:=c.frame) (a:=c.frame+160) (word:=(word len0)) e
    (.Regidx 2) (.Regidx 11) 160 .x11 id rfl ok97 (alignRead e ok97) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr97))
    read97 put11 rfl (by decide) rfl
  have r97 : Recorded c (event c.base 97 (some (c.frame+160,8))) m97 m98 := by
    apply h97.recorded
    change event c.base 97 ((m97.regs.get? .x2).map (fun y => (y + (160#64),8))) = _
    rw [ptr97]; rfl
  have src98 : m98.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m98,m97,m96,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24] <;> rfl
  have ex98 := Observed.RISCV64.execute_addi (prepared c.base 98 m98) _ (.Regidx 2) (.Regidx 12) 168 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src98)) (put12 _ _)
  let m99 := advanceRegister c.base 98 m98 .x12 (c.frame + 168#64)
  obtain ⟨h98,l99⟩ := l98.writeReg (j:=99) e .x12 (c.frame + 168#64) rfl (by decide) rfl ex98
  have r98 : Recorded c (event c.base 98) m98 m99 := h98.recorded rfl
  have seg : Segment c.base c.caller t (block c.base c.state c.frame c.request c.actions c.receipt c.q g 0 0 [96, 97, 98]) m99 :=
    r96 (r97 (r98 (.done _)))
  refine ⟨m99,seg,rfl,f.same l99.stable rfl,l99.pc,?_⟩
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · simp (disch := decide) only [m99,m98,m97,m96,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24] <;> rfl
  · simp (disch := decide) only [m99,m98,m97,m96,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24] <;> rfl
  · simp (disch := decide) only [m99,m98,m97,m96,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24] <;> rfl
  · simp (disch := decide) only [m99,m98,m97,m96,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24] <;> rfl
  · simp (disch := decide) only [m99,m98,m97,m96,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24] <;> rfl
  · simp (disch := decide) only [m99,m98,m97,m96,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24] <;> rfl
  · simp (disch := decide) only [m99,m98,m97,m96,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24] <;> rfl
  · simp (disch := decide) only [m99,m98,m97,m96,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24] <;> rfl
  · simp (disch := decide) only [m99,m98,m97,m96,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24] <;> rfl
  · simp (disch := decide) only [m99,m98,m97,m96,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24] <;> rfl
  · simp (disch := decide) only [m99,m98,m97,m96,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24] <;> rfl
  · simp (disch := decide) only [m99,m98,m97,m96,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24] <;> rfl
  · simp (disch := decide) only [m99,m98,m97,m96,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24] <;> rfl
  · simp (disch := decide) only [m99,m98,m97,m96,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24] <;> rfl
def afterWire (c : Call) (g : Cursor) (h : Header) (loc : Fin 168) (out : Word) (t : Machine) :=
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
  t.regs.get? .x10 = some (out)

theorem loadLen (e : Boundary c p s) (g : Cursor) (h : Header)
    (out : Word) (len0 : Nat) (f : Frame c p s t)
    (atLoop : afterWire c g h 105 out t)
    (count : loadWord p t (c.frame+184) = word len0) :
    ∃ u, Segment c.base c.caller t (block c.base c.state c.frame c.request c.actions c.receipt c.q g 0 0 [105, 106]) u ∧ u.mem = t.mem ∧ Frame c p s u ∧
      atLen c g h 107 (c.frame+192) out len0 u := by
  obtain ⟨pc,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k10⟩ := atLoop
  have l105 : Live c p s t 105 := f.live e pc
  let m105 := t
  have ptr105 : m105.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m105,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k10] <;> rfl
  have ok105 : c.readable (c.frame+184) 8 := .inl ⟨rfl,.inl (.inl ⟨184,by decide,by decide,rfl⟩)⟩
  have read105 : loadWord p m105 (c.frame+184) = (word len0) := by
    exact count
  let m106 := advanceRegister c.base 105 m105 .x11 ((word len0))
  obtain ⟨h105,l106⟩ := l105.load (j:=106) (ptr:=c.frame) (a:=c.frame+184) (word:=(word len0)) e
    (.Regidx 2) (.Regidx 11) 184 .x11 id rfl ok105 (alignRead e ok105) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr105))
    read105 put11 rfl (by decide) rfl
  have r105 : Recorded c (event c.base 105 (some (c.frame+184,8))) m105 m106 := by
    apply h105.recorded
    change event c.base 105 ((m105.regs.get? .x2).map (fun y => (y + (184#64),8))) = _
    rw [ptr105]; rfl
  have src106 : m106.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m106,m105,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k10] <;> rfl
  have ex106 := Observed.RISCV64.execute_addi (prepared c.base 106 m106) _ (.Regidx 2) (.Regidx 12) 192 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src106)) (put12 _ _)
  let m107 := advanceRegister c.base 106 m106 .x12 (c.frame + 192#64)
  obtain ⟨h106,l107⟩ := l106.writeReg (j:=107) e .x12 (c.frame + 192#64) rfl (by decide) rfl ex106
  have r106 : Recorded c (event c.base 106) m106 m107 := h106.recorded rfl
  have seg : Segment c.base c.caller t (block c.base c.state c.frame c.request c.actions c.receipt c.q g 0 0 [105, 106]) m107 :=
    r105 (r106 (.done _))
  refine ⟨m107,seg,rfl,f.same l107.stable rfl,l107.pc,?_⟩
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · simp (disch := decide) only [m107,m106,m105,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k10] <;> rfl
  · simp (disch := decide) only [m107,m106,m105,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k10] <;> rfl
  · simp (disch := decide) only [m107,m106,m105,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k10] <;> rfl
  · simp (disch := decide) only [m107,m106,m105,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k10] <;> rfl
  · simp (disch := decide) only [m107,m106,m105,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k10] <;> rfl
  · simp (disch := decide) only [m107,m106,m105,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k10] <;> rfl
  · simp (disch := decide) only [m107,m106,m105,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k10] <;> rfl
  · simp (disch := decide) only [m107,m106,m105,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k10] <;> rfl
  · simp (disch := decide) only [m107,m106,m105,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k10] <;> rfl
  · simp (disch := decide) only [m107,m106,m105,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k10] <;> rfl
  · simp (disch := decide) only [m107,m106,m105,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k10] <;> rfl
  · simp (disch := decide) only [m107,m106,m105,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k10] <;> rfl
  · simp (disch := decide) only [m107,m106,m105,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k10] <;> rfl
  · simp (disch := decide) only [m107,m106,m105,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k10] <;> rfl

theorem outStack (e : Boundary c p s) (d : Delta p c.actionMem.Contains m n)
    (k : Nat) (hi : k+8 ≤ 224) :
    loadWord p n (c.frame+word k) = loadWord p m (c.frame+word k) := by
  apply Delta.read e d (fun _ h => .inr (.inr (.inr (.inl h))))
    (fun _ h => .inl (framePart e hi h))
  exact fun x hx ha => e.reserved x (framePart e hi hx) (.inr (.inr (.inl ha)))

end Libp2p.MplexEmit.RISCV64
