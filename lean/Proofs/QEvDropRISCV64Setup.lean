import Proofs.QEvDropRISCV64Locality

namespace Libp2p.QEvDrop.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open QEvent.RISCV64 (Observation applyPeerWrites_regs put_peers)
open VarintLength.RISCV64 (applyPeerWrites patchWord patchWord_mem_congr)
open ShellSize.RISCV64 (execute_addi)

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

theorem next_pc (base : Address) (i j : Fin 33)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    sequential base i = sitePC base j := by
  unfold sequential sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, adjacent]

theorem updated {base : Address} {i : Fin 33} {s : Machine} {r : Register}
    (v : RegisterType r) (noPC : r ≠ .PC) :
    (advanceRegister base i s r v).regs.get? r = some v :=
  (read_put_other _ _ _ _ noPC).trans (read_put _ _ _)

theorem unchanged {base : Address} {i : Fin 33} {s : Machine} {r other : Register}
    (v : RegisterType r) (noPC : other ≠ .PC) (noNext : other ≠ .nextPC) (different : other ≠ r) :
    (advanceRegister base i s r v).regs.get? other = s.regs.get? other :=
  (read_put_other _ _ _ _ noPC).trans ((read_put_other _ _ _ _ different).trans (prepare_read noNext))

theorem stored_reg {p : Placement} {base : Address} {i : Fin 33} {s : Machine} {r : Register}
    (a v : Address) (noPC : r ≠ .PC) (noNext : r ≠ .nextPC) :
    (storeAdvanced p base i s a v).regs.get? r = s.regs.get? r :=
  (read_put_other _ _ _ _ noPC).trans (prepare_read noNext)

theorem stored_mem {p : Placement} {base : Address} {i : Fin 33} {s : Machine} (a v : Address) :
    (storeAdvanced p base i s a v).mem = (patchWord s (p.physical a) v).mem :=
  patchWord_mem_congr _ _ _ _ rfl

theorem read_prepared {base : Address} {i : Fin 33} {s m : Machine} {r : Register} {v : RegisterType r}
    (eq : m.regs = (prepare base i s).regs) (allowed : r ≠ .nextPC)
    (before : s.regs.get? r = some v) : m.regs.get? r = some v := by
  rw [eq, prepare_read allowed, before]

theorem read1 (m : Machine) (v : Address) (live : m.regs.get? .x1 = some v) :
    (rX_bits (.Regidx 1)).run m = .ok v m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x1 _ live] <;>
    exact run_read m .x1 _ live

theorem read2 (m : Machine) (v : Address) (live : m.regs.get? .x2 = some v) :
    (rX_bits (.Regidx 2)).run m = .ok v m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x2 _ live] <;>
    exact run_read m .x2 _ live

theorem read5 (m : Machine) (v : Address) (live : m.regs.get? .x5 = some v) :
    (rX_bits (.Regidx 5)).run m = .ok v m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x5 _ live] <;>
    exact run_read m .x5 _ live

theorem read6 (m : Machine) (v : Address) (live : m.regs.get? .x6 = some v) :
    (rX_bits (.Regidx 6)).run m = .ok v m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x6 _ live] <;>
    exact run_read m .x6 _ live

theorem read10 (m : Machine) (v : Address) (live : m.regs.get? .x10 = some v) :
    (rX_bits (.Regidx 10)).run m = .ok v m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x10 _ live] <;>
    exact run_read m .x10 _ live

theorem read11 (m : Machine) (v : Address) (live : m.regs.get? .x11 = some v) :
    (rX_bits (.Regidx 11)).run m = .ok v m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x11 _ live] <;>
    exact run_read m .x11 _ live

theorem stack_slot (c : Call) (i : Nat) (hi : i % 8 = 0)
    (aligned : c.frameBase.toNat % 8 = 0) : (c.slot i).toNat % 8 = 0 :=
  aligned_offset _ i aligned hi

structure AtSite (c : Call) (p : Placement) (before s : Machine) (i : Fin 33) : Prop where
  stable : Stable p before s
  loaded : Loaded c p s
  pc : s.regs.get? .PC = some (sitePC c.base i)

theorem AtSite.register {c : Call} {p : Placement} {before s : Machine} {i j : Fin 33}
    (here : AtSite c p before s i) (r : Register) (v : RegisterType r)
    (allowed : volatile r = true)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    AtSite c p before (advanceRegister c.base i s r v) j :=
  ⟨advance_stable here.stable _ _ _ _ allowed, here.loaded.memory rfl,
    (read_put _ _ _).trans (congrArg some (next_pc _ _ _ adjacent))⟩

theorem AtSite.store {c : Call} {p : Placement} {before s : Machine} {i j : Fin 33}
    (entry : Entry c p before) (here : AtSite c p before s i) (a v : Address)
    (allowed : c.writable a)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    AtSite c p before (storeAdvanced p c.base i s a v) j :=
  ⟨(((here.stable.put .nextPC _ rfl).patch _ _ (entry.ordinary _ allowed)).put .PC _ rfl),
    (entry.patchLoaded here.loaded allowed v).memory (stored_mem a v),
    (read_put _ _ _).trans (congrArg some (next_pc _ _ _ adjacent))⟩

theorem ClosedRun.append {c : Call} {p : Placement} {s t u : Machine} {xs ys : List Event}
    (a : ClosedRun c p s xs t) (b : ClosedRun c p t ys u) : ClosedRun c p s (xs ++ ys) u := by
  induction a with
  | done => exact b
  | next one rest ih => exact .next one (ih b)

theorem register_chain {c : Call} {p : Placement} {i : Fin 33} {s t : Machine}
    {e : Observation} {es : List Event} {u : Machine}
    (step : ClosedStep c p i e s t) (rest : ClosedRun c p t es u) :
    ClosedRun c p s (.inl e :: es) u :=
  .next (fun writes safe => step.edge writes safe) rest

theorem entrySite {c : Call} {p : Placement} {s : Machine} (e : Entry c p s) : AtSite c p s s 0 := by
  refine ⟨Stable.refl p s, ⟨e.wrapper, e.leafCode.image⟩, ?_⟩
  change s.regs.get? .PC = some (c.base + 0#64)
  rw [BitVec.add_zero]
  exact e.pc

theorem ready_storeLink {c : Call} {p : Placement} {s : Machine} (e : Entry c p s) :
    ∃ t, AtSite c p s t 2 ∧ t.regs.get? .x2 = some c.frameBase ∧
      t.regs.get? .x11 = some c.input ∧ t.regs.get? .x10 = some c.events ∧
      t.mem = (patchWord s (p.physical (c.slot 72)) c.returnPC).mem ∧
      ClosedRun c p s [.inl (wrapperEvent c 0), .inl (wrapperEvent c 1 (some (true, c.slot 72, 8)))] t := by
  have start := entrySite e
  have aligned := frame_aligned e.stackAligned e.stackFits
  let t1 := advanceRegister c.base 0 s .x2 c.frameBase
  have step0 : ClosedStep c p 0 (wrapperEvent c 0) s t1 := by
    apply ClosedStep.writeRegister e start.stable start.loaded 0 start.pc .x2 c.frameBase (by decide) rfl
    intro m same
    change (execute_ITYPE (-80#12) (.Regidx 2) (.Regidx 2) .ADDI).run m = _
    unfold Call.frameBase
    rw [BitVec.sub_eq_add_neg]
    exact MplexHeader.RISCV64.execute_stack_adjust m c.stack (-80#12)
      (read_prepared (base := c.base) (i := 0) (s := s) same (by decide) e.stackReg)
  have scene1 : AtSite c p s t1 1 := start.register .x2 c.frameBase rfl rfl
  have sp1 : t1.regs.get? .x2 = some c.frameBase := updated _ (by decide)
  have link1 : t1.regs.get? .x1 = some c.returnPC :=
    (unchanged (base := c.base) (i := 0) (s := s) (r := .x2) (other := .x1) c.frameBase
      (by decide) (by decide) (by decide)).trans e.link
  have input1 : t1.regs.get? .x11 = some c.input :=
    (unchanged (base := c.base) (i := 0) (s := s) (r := .x2) (other := .x11) c.frameBase
      (by decide) (by decide) (by decide)).trans e.countArg
  have state1 : t1.regs.get? .x10 = some c.events :=
    (unchanged (base := c.base) (i := 0) (s := s) (r := .x2) (other := .x10) c.frameBase
      (by decide) (by decide) (by decide)).trans e.stateArg
  let t2 := storeAdvanced p c.base 1 t1 (c.slot 72) c.returnPC
  have step1 : ClosedStep c p 1 (wrapperEvent c 1 (some (true, c.slot 72, 8))) t1 t2 := by
    apply ClosedStep.store e scene1.stable scene1.loaded 1 scene1.pc (.Regidx 1) (.Regidx 2) 72 rfl
      c.frameBase (c.slot 72) rfl (.inr (.inl rfl)) (stack_slot c 72 (by decide) aligned) c.returnPC
    · intro m same
      exact read2 m _ (read_prepared (base := c.base) (i := 1) (s := t1) same (by decide) sp1)
    · intro m same
      exact read1 m _ (read_prepared (base := c.base) (i := 1) (s := t1) same (by decide) link1)
    · change wrapperEvent c 1 ((t1.regs.get? .x2).map fun p => (true,p+72,8)) = _
      rw [sp1]
      rfl
  have scene2 : AtSite c p s t2 2 := scene1.store e _ _ (.inr (.inl rfl)) rfl
  have saved {r : Register} (noPC : r ≠ .PC) (noNext : r ≠ .nextPC) :
      t2.regs.get? r = t1.regs.get? r :=
    stored_reg (c.slot 72) c.returnPC noPC noNext
  refine ⟨t2, scene2, (saved (by decide) (by decide)).trans sp1,
    (saved (by decide) (by decide)).trans input1, (saved (by decide) (by decide)).trans state1,
    ?_, register_chain step0 (register_chain step1 (.done _))⟩
  exact (stored_mem (c.slot 72) c.returnPC).trans (patchWord_mem_congr _ _ _ _ rfl)

end Libp2p.QEvDrop.RISCV64
