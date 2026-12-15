import Proofs.PeerEvictRISCV64Branch

noncomputable section
namespace Libp2p.PeerEvict.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


theorem nonzero {q : Request} {i : Nat} (v : Valid q) (lt : i < q.count) : BitVec.ofNat 64 (i+1) ≠ 0#64 := by
  have := v.2
  unfold PeerAt.maxPeers at this
  intro h
  have z := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at z
  omega

theorem decrease (i : Nat) : BitVec.ofNat 64 (i+1) - 1#64 = BitVec.ofNat 64 i := by
  rw [BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _


theorem loadState {k : Nat} (e : Boundary c p s) (l : Live c p s t 11)
    (lt : k < c.q.count) (mem : t.mem = (spills c p s).mem)
    (ptr : t.regs.get? .x6 = some (peer c.peers k)) :
    let n := advanceRegister c.base 11 t .x7 ((c.q.entry k).state.setWidth 64)
    Edge c 11 t n ∧ Live c p s n 12 := by
  apply l.writeReg e .x7 _ rfl (by decide) rfl
  let m := prepared c.base 11 t
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  obtain ⟨status,mode,ms,mprv,user,translation⟩ := e.dataProfile _ prep
  have src := reg6 m _ ((prepare_read (by decide)).trans ptr)
  have word : mappedBytes (p.view m) (peer c.peers k + 4) 4 = (c.q.entry k).state := by
    have eq : p.view m = p.view (spills c p s) := by
      have mx : m.mem = (spills c p s).mem := mem
      simp only [Placement.view,mx]
    rw [eq]
    refine (mapped_equal 4 ?_).trans (e.table k lt).1
    intro j hj
    apply spillsAway e (e.frameRecord k lt)
    change (c.record k).Contains (peer c.peers k + BitVec.ofNat 64 4 + BitVec.ofNat 64 j)
    rw [address_offset]
    exact region_contains_offset _ (e.recordValid k lt) _ (by change 4+j < 184; omega)
  have align : (peer c.peers k+4).toNat % 4 = 0 := by
    have := e.recordAligned k lt
    simp [BitVec.toNat_add]; omega
  have rd := IdxFind.RISCV64.cell_vmem_from_RAM _ status mode ms mprv user translation
    (e.read _ prep _ _ (.state k lt)).ordinary align src
    (show peer c.peers k + sign_extend (m := 64) (4#12) = peer c.peers k+4 from rfl)
    (e.readUnmasked _ prep _ _ (.state k lt))
  rw [word] at rd
  exact ShellAddress.RISCV64.executeUnsignedLoad m _ 4 (.Regidx 6) (.Regidx 7) 4 (.inr (.inl rfl))
    _ rd (put7 m _)

def first (c : Call) (k : Nat) : List Observation :=
  [event c.base 7,event c.base 8,event c.base 9,event c.base 10,event c.base 11 (some (peer c.peers k+4,4))]

structure Inspect (c : Call) (p : Mapping) (s t : Machine) (k : Nat) : Prop where
  live : Live c p s t 12
  mem : t.mem = (spills c p s).mem
  sp : t.regs.get? .x2 = some c.frameBase
  shape : t.regs.get? .x10 = some c.shape
  rows : t.regs.get? .x11 = some c.rows
  peers : t.regs.get? .x12 = some c.peers
  output : t.regs.get? .x13 = some c.output
  count : t.regs.get? .x14 = some (BitVec.ofNat 64 k)
  best : t.regs.get? .x15 = some (number (winner c.q (k+1)))
  least : t.regs.get? .x16 = some (expiry c.q (winner c.q (k+1)))
  stride : t.regs.get? .x17 = some 184#64
  two : t.regs.get? .x5 = some 2#64
  ptr : t.regs.get? .x6 = some (peer c.peers k)
  state : t.regs.get? .x7 = some ((c.q.entry k).state.setWidth 64)

theorem inspect {k : Nat} (e : Boundary c p s) (h : Invariant c p s t (k+1)) (lt : k < c.q.count) :
    ∃ u, Segment c.base c.caller t (first c k) u ∧ Inspect c p s u k := by
  let t7 := t
  have l7 := h.live
  have nz := nonzero e.valid lt
  let t8 := proceed c.base 7 t7
  have ex7 := branch7 e l7 h.count
  simp only [if_neg nz] at ex7
  obtain ⟨h7,l8⟩ := l7.fall (j := 8) e rfl ex7
  have edge7 : Recorded c (event c.base 7) t7 t8 := h7.recorded rfl
  have r8x14 : t8.regs.get? .x14 = some (BitVec.ofNat 64 (k+1)) := by
    simp only [t8]
    repeat first | rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)] | rw [proceeded _ _ _ _ (by decide) (by decide)] | rw [redirected _ _ _ _ _ (by decide) (by decide)] | rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
    exact h.count
  let t9 := advanceRegister c.base 8 t8 .x14 (BitVec.ofNat 64 (k+1) + (-1#64))
  obtain ⟨h8,l9⟩ := l8.writeReg (j := 9) e .x14 (BitVec.ofNat 64 (k+1) + (-1#64)) rfl (by decide) rfl
    (ShellSize.RISCV64.execute_addi _ _ _ (.Regidx 14) (-1) _
      (reg14 (prepared c.base 8 t8) _ ((prepare_read (by decide)).trans r8x14)) (put14 _ _))
  have edge8 : Recorded c (event c.base 8) t8 t9 := h8.recorded rfl
  have dec : BitVec.ofNat 64 (k+1) + (-1#64) = BitVec.ofNat 64 k := by
    rw [← BitVec.sub_eq_add_neg]; exact decrease k
  have r9x14 : t9.regs.get? .x14 = some (BitVec.ofNat 64 k) :=
    (advance_known _ _ _ _ _ (by decide)).trans (congrArg some dec)
  have r9x17 : t9.regs.get? .x17 = some (184#64) := by
    simp only [t9,t8]
    repeat first | rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)] | rw [proceeded _ _ _ _ (by decide) (by decide)] | rw [redirected _ _ _ _ _ (by decide) (by decide)] | rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
    exact h.stride
  let t10 := advanceRegister c.base 9 t9 .x6 (BitVec.ofNat 64 k * 184#64)
  obtain ⟨h9,l10⟩ := l9.writeReg (j := 10) e .x6 (BitVec.ofNat 64 k * 184#64) rfl (by decide) rfl
    (ShellSize.RISCV64.execute_multiply _ _ _ (.Regidx 6) _ _ _
      (reg14 (prepared c.base 9 t9) _ ((prepare_read (by decide)).trans r9x14)) (reg17 (prepared c.base 9 t9) _ ((prepare_read (by decide)).trans r9x17)) (put6 _ _))
  have edge9 : Recorded c (event c.base 9) t9 t10 := h9.recorded rfl
  have r10x6 : t10.regs.get? .x6 = some (BitVec.ofNat 64 k * 184#64) :=
    advance_known _ _ _ _ _ (by decide)
  have r10x12 : t10.regs.get? .x12 = some (c.peers) := by
    simp only [t10,t9,t8]
    repeat first | rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)] | rw [proceeded _ _ _ _ (by decide) (by decide)] | rw [redirected _ _ _ _ _ (by decide) (by decide)] | rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
    exact h.peers
  let t11 := advanceRegister c.base 10 t10 .x6 (c.peers + BitVec.ofNat 64 k * 184#64)
  obtain ⟨h10,l11⟩ := l10.writeReg (j := 11) e .x6 (c.peers + BitVec.ofNat 64 k * 184#64) rfl (by decide) rfl
    (ShellSize.RISCV64.execute_add _ _ _ (.Regidx 6) _ _ _
      (reg12 (prepared c.base 10 t10) _ ((prepare_read (by decide)).trans r10x12)) (reg6 (prepared c.base 10 t10) _ ((prepare_read (by decide)).trans r10x6)) (put6 _ _))
  have edge10 : Recorded c (event c.base 10) t10 t11 := h10.recorded rfl
  have r11x6 : t11.regs.get? .x6 = some (peer c.peers k) := by
    rw [peer_equation]; exact advance_known _ _ _ _ _ (by decide)
  let t12 := advanceRegister c.base 11 t11 .x7 ((c.q.entry k).state.setWidth 64)
  obtain ⟨h11,l12⟩ := loadState e l11 lt h.mem r11x6
  have edge11 : Recorded c (event c.base 11 (some (peer c.peers k+4,4))) t11 t12 := by
    apply h11.recorded
    change event c.base 11 ((t11.regs.get? .x6).map (fun x => (x + 4#64,4))) = _
    rw [r11x6]; rfl
  refine ⟨t12,edge7 (edge8 (edge9 (edge10 (edge11 (.done _))))),l12,h.mem,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [t12,t11,t10,t9,t8]
    repeat first | rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)] | rw [proceeded _ _ _ _ (by decide) (by decide)] | rw [redirected _ _ _ _ _ (by decide) (by decide)] | rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
    exact h.sp
  · simp only [t12,t11,t10,t9,t8]
    repeat first | rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)] | rw [proceeded _ _ _ _ (by decide) (by decide)] | rw [redirected _ _ _ _ _ (by decide) (by decide)] | rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
    exact h.shape
  · simp only [t12,t11,t10,t9,t8]
    repeat first | rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)] | rw [proceeded _ _ _ _ (by decide) (by decide)] | rw [redirected _ _ _ _ _ (by decide) (by decide)] | rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
    exact h.rows
  · simp only [t12,t11,t10,t9,t8]
    repeat first | rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)] | rw [proceeded _ _ _ _ (by decide) (by decide)] | rw [redirected _ _ _ _ _ (by decide) (by decide)] | rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
    exact h.peers
  · simp only [t12,t11,t10,t9,t8]
    repeat first | rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)] | rw [proceeded _ _ _ _ (by decide) (by decide)] | rw [redirected _ _ _ _ _ (by decide) (by decide)] | rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
    exact h.output
  · simp only [t12,t11,t10,t9,t8]
    repeat first | rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)] | rw [proceeded _ _ _ _ (by decide) (by decide)] | rw [redirected _ _ _ _ _ (by decide) (by decide)] | rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
    exact r9x14
  · simp only [t12,t11,t10,t9,t8]
    repeat first | rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)] | rw [proceeded _ _ _ _ (by decide) (by decide)] | rw [redirected _ _ _ _ _ (by decide) (by decide)] | rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
    exact h.best
  · simp only [t12,t11,t10,t9,t8]
    repeat first | rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)] | rw [proceeded _ _ _ _ (by decide) (by decide)] | rw [redirected _ _ _ _ _ (by decide) (by decide)] | rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
    exact h.least
  · simp only [t12,t11,t10,t9,t8]
    repeat first | rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)] | rw [proceeded _ _ _ _ (by decide) (by decide)] | rw [redirected _ _ _ _ _ (by decide) (by decide)] | rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
    exact h.stride
  · simp only [t12,t11,t10,t9,t8]
    repeat first | rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)] | rw [proceeded _ _ _ _ (by decide) (by decide)] | rw [redirected _ _ _ _ _ (by decide) (by decide)] | rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
    exact h.two
  · simp only [t12,t11,t10,t9,t8]
    repeat first | rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)] | rw [proceeded _ _ _ _ (by decide) (by decide)] | rw [redirected _ _ _ _ _ (by decide) (by decide)] | rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
    exact r11x6
  · simp only [t12,t11,t10,t9,t8]
    repeat first | rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)] | rw [proceeded _ _ _ _ (by decide) (by decide)] | rw [redirected _ _ _ _ _ (by decide) (by decide)] | rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
    exact advance_known _ _ _ _ _ (by decide)

end Libp2p.PeerEvict.RISCV64
