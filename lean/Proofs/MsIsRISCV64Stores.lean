import Proofs.MsIsRISCV64Body

namespace Libp2p.MsIs.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation)
open VarintLength.RISCV64 (patchWord patchWord_mem_congr)

set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

def jobWrites (c : Call) : List (Address × Address) :=
  [(c.slot 2,136),(c.slot 3,c.header),(c.slot 4,c.count),(c.slot 5,0),
   (c.slot 6,c.held-c.header),(c.slot 7,c.count)]

def patchWords (p : Placement) (s : Machine) (ws : List (Address × Address)) : Machine :=
  ws.foldl (fun m w => patchWord m (p.physical w.1) w.2) s

theorem patchWords_mem (p : Placement) (ws : List (Address × Address)) {s t : Machine}
    (same : s.mem = t.mem) : (patchWords p s ws).mem = (patchWords p t ws).mem := by
  induction ws generalizing s t with
  | nil => exact same
  | cons w tail ih => exact ih (patchWord_mem_congr _ _ _ _ same)

theorem stackStore {c : Call} {p : Placement} {s t : Machine} {i j : Fin 24}
    (e : Entry c p s) (here : AtSite c p s t i)
    (sp : t.regs.get? .x2 = some c.job) (slot : Fin 10) (lower : 2 ≤ slot.val)
    (src : regidx) (disp : BitVec 12) (word : Address)
    (shape : (siteAt i).scalar = .STORE (disp, src, .Regidx 2, 8))
    (offset : disp.signExtend 64 = BitVec.ofNat 64 (8 * slot.val - 16))
    (read : ∀ m, m.regs = (prepare c.base i t).regs → (rX_bits src).run m = .ok word m)
    (obs : observed c i t = wrapperEvent c i)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    ClosedStep c p i t (storeAdvanced p c.base i t (c.slot slot.val) word) ∧
      AtSite c p s (storeAdvanced p c.base i t (c.slot slot.val) word) j := by
  refine ⟨?_, here.store e _ _ (slot_permitted c slot) adjacent⟩
  apply ClosedStep.store e here.stable here.loaded i here.pc src (.Regidx 2) disp shape
    c.job (c.slot slot.val) (offset ▸ stack_index c slot.val lower) (slot_permitted c slot)
    (stack_slot c slot.val e.stackAligned e.stackLower) word
  · intro m same
    exact read2 m c.job (read_prepared (base := c.base) (i := i) (s := t) same (by decide) sp)
  · exact read
  · exact obs

theorem writeDescriptor {c : Call} {p : Placement} {s t : Machine}
    (e : Entry c p s) (here : AtSite c p s t 10)
    (sp : t.regs.get? .x2 = some c.job) (headerReg : t.regs.get? .x6 = some c.header)
    (countReg : t.regs.get? .x5 = some c.count)
    (restReg : t.regs.get? .x7 = some (c.held - c.header))
    (limitReg : t.regs.get? .x28 = some (136#64)) :
    ∃ t1 t2 t3 t4 t5 u,
      ClosedStep c p 10 t t1 ∧ ClosedStep c p 11 t1 t2 ∧ ClosedStep c p 12 t2 t3 ∧
      ClosedStep c p 13 t3 t4 ∧ ClosedStep c p 14 t4 t5 ∧ ClosedStep c p 15 t5 u ∧
      AtSite c p s u 16 ∧
      (∀ r, r ≠ .PC → r ≠ .nextPC → u.regs.get? r = t.regs.get? r) ∧
      u.mem = (patchWords p t (jobWrites c)).mem := by
  let t0 := t
  let t1 := storeAdvanced p c.base 10 t0 (c.slot 2) 136#64
  let t2 := storeAdvanced p c.base 11 t1 (c.slot 3) c.header
  let t3 := storeAdvanced p c.base 12 t2 (c.slot 4) c.count
  let t4 := storeAdvanced p c.base 13 t3 (c.slot 5) 0#64
  let t5 := storeAdvanced p c.base 14 t4 (c.slot 6) (c.held - c.header)
  let t6 := storeAdvanced p c.base 15 t5 (c.slot 7) c.count
  have scene0 := here
  have keep0 (r : Register) : t0.regs.get? r = t.regs.get? r := rfl
  have sp0 : t0.regs.get? .x2 = some c.job :=
    (keep0 .x2).trans sp
  have stage0 : ClosedStep c p 10 t0 t1 ∧ AtSite c p s t1 11 := by
    apply stackStore e scene0 sp0 ⟨2, by decide⟩ (by decide) (.Regidx 28) 0
      136#64 rfl rfl
    · intro m eq
      have atReg : t0.regs.get? .x28 = some 136#64 :=
        (keep0 .x28).trans limitReg
      have ready := read_prepared (base := c.base) (i := 10) (s := t0) eq (by decide) atReg
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x28 _ ready] <;>
        exact run_read m .x28 _ ready
    · change Observation.mk _ _ ((t0.regs.get? .x2).map fun a => (true,a,8)) = _
      rw [sp0]
      exact congrArg (fun a => Observation.mk _ _ (some (true,a,8))) ((BitVec.add_zero c.job).symm.trans (stack_index c 2 (by decide)))
    · rfl
  have scene1 := stage0.2
  have keep1 (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) :
      t1.regs.get? r = t.regs.get? r :=
    (stored_reg (p := p) (base := c.base) (i := 10) (s := t0) _ _ pc next).trans
      (keep0 r)
  have sp1 : t1.regs.get? .x2 = some c.job :=
    (keep1 .x2 (by decide) (by decide)).trans sp
  have stage1 : ClosedStep c p 11 t1 t2 ∧ AtSite c p s t2 12 := by
    apply stackStore e scene1 sp1 ⟨3, by decide⟩ (by decide) (.Regidx 6) 8
      c.header rfl rfl
    · intro m eq
      have atReg : t1.regs.get? .x6 = some c.header :=
        (keep1 .x6 (by decide) (by decide)).trans headerReg
      have ready := read_prepared (base := c.base) (i := 11) (s := t1) eq (by decide) atReg
      exact read6 m _ ready
    · change Observation.mk _ _ ((t1.regs.get? .x2).map fun a => (true,a + 8#64,8)) = _
      rw [sp1]
      exact congrArg (fun a => Observation.mk _ _ (some (true,a,8))) (stack_index c 3 (by decide))
    · rfl
  have scene2 := stage1.2
  have keep2 (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) :
      t2.regs.get? r = t.regs.get? r :=
    (stored_reg (p := p) (base := c.base) (i := 11) (s := t1) _ _ pc next).trans
      (keep1 r pc next)
  have sp2 : t2.regs.get? .x2 = some c.job :=
    (keep2 .x2 (by decide) (by decide)).trans sp
  have stage2 : ClosedStep c p 12 t2 t3 ∧ AtSite c p s t3 13 := by
    apply stackStore e scene2 sp2 ⟨4, by decide⟩ (by decide) (.Regidx 5) 16
      c.count rfl rfl
    · intro m eq
      have atReg : t2.regs.get? .x5 = some c.count :=
        (keep2 .x5 (by decide) (by decide)).trans countReg
      have ready := read_prepared (base := c.base) (i := 12) (s := t2) eq (by decide) atReg
      exact read5 m _ ready
    · change Observation.mk _ _ ((t2.regs.get? .x2).map fun a => (true,a + 16#64,8)) = _
      rw [sp2]
      exact congrArg (fun a => Observation.mk _ _ (some (true,a,8))) (stack_index c 4 (by decide))
    · rfl
  have scene3 := stage2.2
  have keep3 (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) :
      t3.regs.get? r = t.regs.get? r :=
    (stored_reg (p := p) (base := c.base) (i := 12) (s := t2) _ _ pc next).trans
      (keep2 r pc next)
  have sp3 : t3.regs.get? .x2 = some c.job :=
    (keep3 .x2 (by decide) (by decide)).trans sp
  have stage3 : ClosedStep c p 13 t3 t4 ∧ AtSite c p s t4 14 := by
    apply stackStore e scene3 sp3 ⟨5, by decide⟩ (by decide) (.Regidx 0) 24
      0#64 rfl rfl
    · intro m eq
      rfl
    · change Observation.mk _ _ ((t3.regs.get? .x2).map fun a => (true,a + 24#64,8)) = _
      rw [sp3]
      exact congrArg (fun a => Observation.mk _ _ (some (true,a,8))) (stack_index c 5 (by decide))
    · rfl
  have scene4 := stage3.2
  have keep4 (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) :
      t4.regs.get? r = t.regs.get? r :=
    (stored_reg (p := p) (base := c.base) (i := 13) (s := t3) _ _ pc next).trans
      (keep3 r pc next)
  have sp4 : t4.regs.get? .x2 = some c.job :=
    (keep4 .x2 (by decide) (by decide)).trans sp
  have stage4 : ClosedStep c p 14 t4 t5 ∧ AtSite c p s t5 15 := by
    apply stackStore e scene4 sp4 ⟨6, by decide⟩ (by decide) (.Regidx 7) 32
      (c.held - c.header) rfl rfl
    · intro m eq
      have atReg : t4.regs.get? .x7 = some (c.held - c.header) :=
        (keep4 .x7 (by decide) (by decide)).trans restReg
      have ready := read_prepared (base := c.base) (i := 14) (s := t4) eq (by decide) atReg
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x7 _ ready] <;>
        exact run_read m .x7 _ ready
    · change Observation.mk _ _ ((t4.regs.get? .x2).map fun a => (true,a + 32#64,8)) = _
      rw [sp4]
      exact congrArg (fun a => Observation.mk _ _ (some (true,a,8))) (stack_index c 6 (by decide))
    · rfl
  have scene5 := stage4.2
  have keep5 (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) :
      t5.regs.get? r = t.regs.get? r :=
    (stored_reg (p := p) (base := c.base) (i := 14) (s := t4) _ _ pc next).trans
      (keep4 r pc next)
  have sp5 : t5.regs.get? .x2 = some c.job :=
    (keep5 .x2 (by decide) (by decide)).trans sp
  have stage5 : ClosedStep c p 15 t5 t6 ∧ AtSite c p s t6 16 := by
    apply stackStore e scene5 sp5 ⟨7, by decide⟩ (by decide) (.Regidx 5) 40
      c.count rfl rfl
    · intro m eq
      have atReg : t5.regs.get? .x5 = some c.count :=
        (keep5 .x5 (by decide) (by decide)).trans countReg
      have ready := read_prepared (base := c.base) (i := 15) (s := t5) eq (by decide) atReg
      exact read5 m _ ready
    · change Observation.mk _ _ ((t5.regs.get? .x2).map fun a => (true,a + 40#64,8)) = _
      rw [sp5]
      exact congrArg (fun a => Observation.mk _ _ (some (true,a,8))) (stack_index c 7 (by decide))
    · rfl
  have scene6 := stage5.2
  have keep6 (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) :
      t6.regs.get? r = t.regs.get? r :=
    (stored_reg (p := p) (base := c.base) (i := 15) (s := t5) _ _ pc next).trans
      (keep5 r pc next)
  exact ⟨t1,t2,t3,t4,t5,t6,stage0.1,stage1.1,stage2.1,stage3.1,stage4.1,stage5.1,scene6,keep6,rfl⟩

end Libp2p.MsIs.RISCV64
