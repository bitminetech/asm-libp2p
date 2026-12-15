import Proofs.SeenFindRISCV64Call

noncomputable section
namespace Libp2p.SeenFind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg11 reg12 put5 put6 put7 put11 put12)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}




def scaled (q : IdxFind.Request) := BitVec.ofNat 64 q.stride * IdxFind.reference q
def candidate (q : IdxFind.Request) := scaled q + BitVec.ofNat 64 q.table
def mask (q : IdxFind.Request) := Room.RISCV64.borrow 0 (IdxFind.reference q + 1)

theorem calculated (e : Boundary c p s) : candidate c.q * mask c.q = reference c.q := by
  have same := convert e.valid
  dsimp only at same
  rw [← same]
  unfold candidate scaled mask Room.RISCV64.borrow
  by_cases miss : IdxFind.reference c.q = IdxFind.sentinel
  · rw [miss]; simp [IdxFind.sentinel]
  · have pos : 0 < IdxFind.reference c.q + 1 := by
      unfold IdxFind.sentinel at miss
      bv_omega
    rw [if_pos pos,if_neg miss]
    simp [BitVec.mul_comm,BitVec.add_comm]

theorem finish (e : Boundary c p s) (h : Resume c p s t) :
    ∃ f, Segment c.base c.caller t (afterCall c) f ∧ Stable p s f ∧
    f.regs.get? .PC = some c.caller ∧ f.regs.get? .x2 = some c.stack ∧
    f.regs.get? .x1 = some c.caller ∧ f.regs.get? .x10 = some 0#64 ∧
    f.mem = (expected c p s).mem := by
  have l5 := h.live
  let t5 := t
  have maps : p.view t = p.view (result c p s) := by simp only [Placement.view,h.mem]
  have src := (slotReads e).1
  have dst := (slotReads e).2.1
  have out : mappedBytes (p.view (result c p s)) c.output 8 = IdxFind.reference c.q :=
    mapped_saved_word _ _ _ _ (e.contiguous _ (.inr rfl))
  have stride : mappedBytes (p.view (result c p s)) (c.input+24) 8 = BitVec.ofNat 64 c.q.stride :=
    (headerRead e 24 (by decide)).trans e.data.2.2.2.1
  have table : mappedBytes (p.view (result c p s)) (c.input+16) 8 = BitVec.ofNat 64 c.q.table :=
    (headerRead e 16 (by decide)).trans e.data.2.2.1
  have reg2at5 : t5.regs.get? .x2 = some (c.frameBase) := by
    exact h.sp
  let t6 := advanceRegister c.base 5 t5 .x11 (c.input)
  obtain ⟨h5,l6⟩ := l5.load (j := 6) (ptr := c.frameBase) (a := c.slot 8) (word := c.input) e
    (.Regidx 2) (.Regidx 11) 8 .x11 id rfl (.inr ⟨.inl (slot8 c),rfl⟩)
    (stackAligned e 8 (by decide)) rfl
    (read_x2 _ _ (by rw [prepare_read (by decide)]; exact reg2at5))
    (by change mappedBytes (p.view t) (c.slot 8) 8 = _; rw [maps]; exact src)
    put11 rfl (by decide) rfl
  have edge5 : Recorded c (event c.base 5 (some (c.slot 8,8))) t5 t6 := by
    apply h5.recorded
    change event c.base 5 ((t5.regs.get? .x2).map (fun x => (x + 8#64,8))) = _
    rw [reg2at5]
    rfl
  have reg2at6 : t6.regs.get? .x2 = some (c.frameBase) := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact reg2at5
  let t7 := advanceRegister c.base 6 t6 .x12 (c.output)
  obtain ⟨h6,l7⟩ := l6.load (j := 7) (ptr := c.frameBase) (a := c.slot 16) (word := c.output) e
    (.Regidx 2) (.Regidx 12) 16 .x12 id rfl (.inr ⟨.inl (slot16 c),rfl⟩)
    (stackAligned e 16 (by decide)) rfl
    (read_x2 _ _ (by rw [prepare_read (by decide)]; exact reg2at6))
    (by change mappedBytes (p.view t) (c.slot 16) 8 = _; rw [maps]; exact dst)
    put12 rfl (by decide) rfl
  have edge6 : Recorded c (event c.base 6 (some (c.slot 16,8))) t6 t7 := by
    apply h6.recorded
    change event c.base 6 ((t6.regs.get? .x2).map (fun x => (x + 16#64,8))) = _
    rw [reg2at6]
    rfl
  have reg12at7 : t7.regs.get? .x12 = some (c.output) := by
    exact advance_known _ _ _ _ _ (by decide)
  let t8 := advanceRegister c.base 7 t7 .x5 (IdxFind.reference c.q)
  obtain ⟨h7,l8⟩ := l7.load (j := 8) (ptr := c.output) (a := c.output) (word := IdxFind.reference c.q) e
    (.Regidx 12) (.Regidx 5) 0 .x5 id rfl (.inr ⟨.inr rfl,rfl⟩)
    e.outputAligned (BitVec.add_zero _)
    (reg12 _ _ (by rw [prepare_read (by decide)]; exact reg12at7))
    (by change mappedBytes (p.view t) (c.output) 8 = _; rw [maps]; exact out)
    put5 rfl (by decide) rfl
  have edge7 : Recorded c (event c.base 7 (some (c.output,8))) t7 t8 := by
    apply h7.recorded
    change event c.base 7 ((t7.regs.get? .x12).map (fun x => (x + 0#64,8))) = _
    rw [reg12at7]
    simp only [Option.map_some,BitVec.add_zero]
  have reg11at8 : t8.regs.get? .x11 = some (c.input) := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact advance_known _ _ _ _ _ (by decide)
  let t9 := advanceRegister c.base 8 t8 .x6 (BitVec.ofNat 64 c.q.stride)
  obtain ⟨h8,l9⟩ := l8.load (j := 9) (ptr := c.input) (a := c.input+24) (word := BitVec.ofNat 64 c.q.stride) e
    (.Regidx 11) (.Regidx 6) 24 .x6 id rfl (.inl (.header 3 (by decide)))
    (aligned_offset c.input 24 e.inputAligned (by decide)) rfl
    (reg11 _ _ (by rw [prepare_read (by decide)]; exact reg11at8))
    (by change mappedBytes (p.view t) (c.input+24) 8 = _; rw [maps]; exact stride)
    put6 rfl (by decide) rfl
  have edge8 : Recorded c (event c.base 8 (some (c.input+24,8))) t8 t9 := by
    apply h8.recorded
    change event c.base 8 ((t8.regs.get? .x11).map (fun x => (x + 24#64,8))) = _
    rw [reg11at8]
    rfl
  have reg6at9 : t9.regs.get? .x6 = some (BitVec.ofNat 64 c.q.stride) := by
    exact advance_known _ _ _ _ _ (by decide)
  have reg5at9 : t9.regs.get? .x5 = some (IdxFind.reference c.q) := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact advance_known _ _ _ _ _ (by decide)
  let t10 := advanceRegister c.base 9 t9 .x6 (scaled c.q)
  have effect9 : (executeScalar (siteAt 9).scalar).run (prepared c.base 9 t9) =
      .ok (.Retire_Success ()) (put (prepared c.base 9 t9) .x6 (scaled c.q)) := by
    exact ShellSize.RISCV64.execute_multiply _ (.Regidx 6) (.Regidx 5) (.Regidx 6)
      (BitVec.ofNat 64 c.q.stride) (IdxFind.reference c.q) _ (reg6 _ _ (by rw [prepare_read (by decide)]; exact reg6at9))
      (reg5 _ _ (by rw [prepare_read (by decide)]; exact reg5at9)) (put6 _ _)
  obtain ⟨h9,l10⟩ := l9.writeReg (j := 10) e .x6 (scaled c.q) rfl (by decide) rfl effect9
  have edge9 : Recorded c (event c.base 9) t9 t10 := h9.recorded rfl
  have reg11at10 : t10.regs.get? .x11 = some (c.input) := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact reg11at8
  let t11 := advanceRegister c.base 10 t10 .x7 (BitVec.ofNat 64 c.q.table)
  obtain ⟨h10,l11⟩ := l10.load (j := 11) (ptr := c.input) (a := c.input+16) (word := BitVec.ofNat 64 c.q.table) e
    (.Regidx 11) (.Regidx 7) 16 .x7 id rfl (.inl (.header 2 (by decide)))
    (aligned_offset c.input 16 e.inputAligned (by decide)) rfl
    (reg11 _ _ (by rw [prepare_read (by decide)]; exact reg11at10))
    (by change mappedBytes (p.view t) (c.input+16) 8 = _; rw [maps]; exact table)
    put7 rfl (by decide) rfl
  have edge10 : Recorded c (event c.base 10 (some (c.input+16,8))) t10 t11 := by
    apply h10.recorded
    change event c.base 10 ((t10.regs.get? .x11).map (fun x => (x + 16#64,8))) = _
    rw [reg11at10]
    rfl
  have reg6at11 : t11.regs.get? .x6 = some (scaled c.q) := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact advance_known _ _ _ _ _ (by decide)
  have reg7at11 : t11.regs.get? .x7 = some (BitVec.ofNat 64 c.q.table) := by
    exact advance_known _ _ _ _ _ (by decide)
  let t12 := advanceRegister c.base 11 t11 .x6 (candidate c.q)
  have effect11 : (executeScalar (siteAt 11).scalar).run (prepared c.base 11 t11) =
      .ok (.Retire_Success ()) (put (prepared c.base 11 t11) .x6 (candidate c.q)) := by
    exact ShellSize.RISCV64.execute_add _ (.Regidx 6) (.Regidx 7) (.Regidx 6)
      (scaled c.q) (BitVec.ofNat 64 c.q.table) _ (reg6 _ _ (by rw [prepare_read (by decide)]; exact reg6at11))
      (reg7 _ _ (by rw [prepare_read (by decide)]; exact reg7at11)) (put6 _ _)
  obtain ⟨h11,l12⟩ := l11.writeReg (j := 12) e .x6 (candidate c.q) rfl (by decide) rfl effect11
  have edge11 : Recorded c (event c.base 11) t11 t12 := h11.recorded rfl
  have reg5at12 : t12.regs.get? .x5 = some (IdxFind.reference c.q) := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact reg5at9
  let t13 := advanceRegister c.base 12 t12 .x5 (IdxFind.reference c.q + 1)
  have effect12 : (executeScalar (siteAt 12).scalar).run (prepared c.base 12 t12) =
      .ok (.Retire_Success ()) (put (prepared c.base 12 t12) .x5 (IdxFind.reference c.q + 1)) := by
    exact ShellSize.RISCV64.execute_addi _ _ (.Regidx 5) (.Regidx 5) 1 (IdxFind.reference c.q)
      (reg5 _ _ (by rw [prepare_read (by decide)]; exact reg5at12)) (put5 _ _)
  obtain ⟨h12,l13⟩ := l12.writeReg (j := 13) e .x5 (IdxFind.reference c.q + 1) rfl (by decide) rfl effect12
  have edge12 : Recorded c (event c.base 12) t12 t13 := h12.recorded rfl
  have reg5at13 : t13.regs.get? .x5 = some (IdxFind.reference c.q + 1) := by
    exact advance_known _ _ _ _ _ (by decide)
  let t14 := advanceRegister c.base 13 t13 .x5 (mask c.q)
  have effect13 : (executeScalar (siteAt 13).scalar).run (prepared c.base 13 t13) =
      .ok (.Retire_Success ()) (put (prepared c.base 13 t13) .x5 (mask c.q)) := by
    exact Room.RISCV64.execute_sltu _ _ (.Regidx 0) (.Regidx 5) (.Regidx 5) 0
      (IdxFind.reference c.q + 1) (by rfl) (reg5 _ _ (by rw [prepare_read (by decide)]; exact reg5at13)) (put5 _ _)
  obtain ⟨h13,l14⟩ := l13.writeReg (j := 14) e .x5 (mask c.q) rfl (by decide) rfl effect13
  have edge13 : Recorded c (event c.base 13) t13 t14 := h13.recorded rfl
  have reg6at14 : t14.regs.get? .x6 = some (candidate c.q) := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact advance_known _ _ _ _ _ (by decide)
  have reg5at14 : t14.regs.get? .x5 = some (mask c.q) := by
    exact advance_known _ _ _ _ _ (by decide)
  let t15 := advanceRegister c.base 14 t14 .x6 (reference c.q)
  have effect14 : (executeScalar (siteAt 14).scalar).run (prepared c.base 14 t14) =
      .ok (.Retire_Success ()) (put (prepared c.base 14 t14) .x6 (reference c.q)) := by
    rw [← calculated e]
    exact ShellSize.RISCV64.execute_multiply _ (.Regidx 6) (.Regidx 5) (.Regidx 6)
      (candidate c.q) (mask c.q) _ (reg6 _ _ (by rw [prepare_read (by decide)]; exact reg6at14))
      (reg5 _ _ (by rw [prepare_read (by decide)]; exact reg5at14)) (put6 _ _)
  obtain ⟨h14,l15⟩ := l14.writeReg (j := 15) e .x6 (reference c.q) rfl (by decide) rfl effect14
  have edge14 : Recorded c (event c.base 14) t14 t15 := h14.recorded rfl
  have reg12at15 : t15.regs.get? .x12 = some (c.output) := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact reg12at7
  have reg6at15 : t15.regs.get? .x6 = some (reference c.q) := by
    exact advance_known _ _ _ _ _ (by decide)
  let t16 := storeAdvanced p c.base 15 t15 c.output (reference c.q)
  obtain ⟨h15,l16⟩ := l15.store (j := 16) (word := reference c.q) (ptr := c.output)
    (a := c.output) e (.Regidx 6) (.Regidx 12) 0 rfl (.inr rfl) e.outputAligned (BitVec.add_zero _)
    (reg12 _ _ (by rw [prepare_read (by decide)]; exact reg12at15))
    (reg6 _ _ (by rw [prepare_read (by decide)]; exact reg6at15)) rfl
  have m16 : t16.mem = (expected c p s).mem :=
    VarintLength.RISCV64.patchWord_mem_congr (prepared c.base 15 t15) (result c p s) _ _ h.mem
  have edge15 : Recorded c (event c.base 15 (some (c.output,8))) t15 t16 := by
    apply h15.recorded
    change event c.base 15 ((t15.regs.get? .x12).map (fun x => (x + 0#64,8))) = _
    rw [reg12at15]
    simp only [Option.map_some,BitVec.add_zero]
  have reg2at16 : t16.regs.get? .x2 = some (c.frameBase) := by
    rw [store_other _ _ _ _ _ _ _ (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact reg2at6
  let t17 := advanceRegister c.base 16 t16 .x1 (c.caller)
  obtain ⟨h16,l17⟩ := l16.load (j := 17) (ptr := c.frameBase) (a := c.slot 0) (word := c.caller) e
    (.Regidx 2) (.Regidx 1) 0 .x1 id rfl (.inr ⟨.inl (slot0 c),rfl⟩)
    (stackAligned e 0 (by decide)) rfl
    (read_x2 _ _ (by rw [prepare_read (by decide)]; exact reg2at16))
    (by change mappedBytes (p.view t16) (c.slot 0) 8 = c.caller; rw [show p.view t16 = p.view (expected c p s) by simp only [Placement.view,m16]]; exact (slotReads e).2.2)
    write_x1 rfl (by decide) rfl
  have edge16 : Recorded c (event c.base 16 (some (c.slot 0,8))) t16 t17 := by
    apply h16.recorded
    change event c.base 16 ((t16.regs.get? .x2).map (fun x => (x + 0#64,8))) = _
    rw [reg2at16]
    rfl
  have reg2at17 : t17.regs.get? .x2 = some (c.frameBase) := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact reg2at16
  let t18 := advanceRegister c.base 17 t17 .x2 c.stack
  have effect17 := execute_stack_adjust (prepared c.base 17 t17) c.frameBase 32#12
    (by rw [prepare_read (by decide)]; exact reg2at17)
  have pop : c.frameBase + (32#12).signExtend 64 = c.stack := BitVec.sub_add_cancel _ _
  rw [pop] at effect17
  obtain ⟨h17,l18⟩ := l17.writeReg (j := 18) e .x2 c.stack rfl (by decide) rfl effect17
  have edge17 : Recorded c (event c.base 17) t17 t18 := h17.recorded rfl
  have reg1at18 : t18.regs.get? .x1 = some (c.caller) := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact advance_known _ _ _ _ _ (by decide)
  have reg2at18 : t18.regs.get? .x2 = some (c.stack) := by
    exact advance_known _ _ _ _ _ (by decide)
  have reg10at18 : t18.regs.get? .x10 = some (0#64) := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      store_other _ _ _ _ _ _ _ (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.resultAt

  have prep : Stable p s (prepared c.base 18 t18) := l18.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 18 t18) c.caller (sequentialTarget c.base 18)
    (by rw [prepare_read (by decide)]; exact reg1at18) (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2
  have edge18 : Recorded c (event c.base 18) t18 (returns c.base c.caller t18) :=
    Edge.recorded (l18.step e ret (read_put _ _ _)) rfl
  have kept (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) :
      (returns c.base c.caller t18).regs.get? r = t18.regs.get? r := by
    rw [returns,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ next,prepare_read next]
  refine ⟨returns c.base c.caller t18,?_,(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,
    (kept .x2 (by decide) (by decide)).trans reg2at18,
    (kept .x1 (by decide) (by decide)).trans reg1at18,
    (kept .x10 (by decide) (by decide)).trans reg10at18,m16⟩
  exact edge5 (edge6 (edge7 (edge8 (edge9 (edge10 (edge11 (edge12 (edge13 (edge14 (edge15 (edge16 (edge17 (edge18 (.done _))))))))))))))

end Libp2p.SeenFind.RISCV64
