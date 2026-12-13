import Proofs.SendsPartialRISCV64Locality

namespace Libp2p.SendsPartial.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation applyPeerWrites_regs put_peers)
open VarintLength.RISCV64 (applyPeerWrites patchWord patchWord_mem_congr)
open ShellSize.RISCV64 (execute_addi)

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

theorem next_pc (base : Address) (i j : Fin 27)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    sequential base i = sitePC base j := by
  unfold sequential sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, adjacent]

theorem updated {base : Address} {i : Fin 27} {s : Machine} {r : Register}
    (v : RegisterType r) (noPC : r ≠ .PC) :
    (advanceRegister base i s r v).regs.get? r = some v :=
  (read_put_other _ _ _ _ noPC).trans (read_put _ _ _)

theorem unchanged {base : Address} {i : Fin 27} {s : Machine} {r other : Register}
    (v : RegisterType r) (noPC : other ≠ .PC) (noNext : other ≠ .nextPC) (different : other ≠ r) :
    (advanceRegister base i s r v).regs.get? other = s.regs.get? other :=
  (read_put_other _ _ _ _ noPC).trans ((read_put_other _ _ _ _ different).trans (prepare_read noNext))

theorem stored_reg {p : Placement} {base : Address} {i : Fin 27} {s : Machine} {r : Register}
    (a v : Address) (noPC : r ≠ .PC) (noNext : r ≠ .nextPC) :
    (storeAdvanced p base i s a v).regs.get? r = s.regs.get? r :=
  (read_put_other _ _ _ _ noPC).trans (prepare_read noNext)

theorem stored_mem {p : Placement} {base : Address} {i : Fin 27} {s : Machine} (a v : Address) :
    (storeAdvanced p base i s a v).mem = (patchWord s (p.physical a) v).mem :=
  patchWord_mem_congr _ _ _ _ rfl

theorem read_prepared {base : Address} {i : Fin 27} {s m : Machine} {r : Register} {v : RegisterType r}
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

theorem stack_slot (c : Call) (i : Nat)
    (aligned : c.frameBase.toNat % 8 = 0) : (c.slot i).toNat % 8 = 0 :=
  aligned_offset _ (8 * i) aligned (by omega)

structure AtSite (c : Call) (p : Placement) (before s : Machine) (i : Fin 27) : Prop where
  stable : Stable p before s
  loaded : Loaded c p s
  pc : s.regs.get? .PC = some (sitePC c.base i)

theorem AtSite.register {c : Call} {p : Placement} {before s : Machine} {i j : Fin 27}
    (here : AtSite c p before s i) (r : Register) (v : RegisterType r)
    (allowed : volatile r = true)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    AtSite c p before (advanceRegister c.base i s r v) j :=
  ⟨advance_stable here.stable _ _ _ _ allowed, here.loaded.memory rfl,
    (read_put _ _ _).trans (congrArg some (next_pc _ _ _ adjacent))⟩

theorem AtSite.store {c : Call} {p : Placement} {before s : Machine} {i j : Fin 27}
    (entry : Entry c p before) (here : AtSite c p before s i) (a v : Address)
    (allowed : c.writable a)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    AtSite c p before (storeAdvanced p c.base i s a v) j :=
  ⟨(((here.stable.put .nextPC _ rfl).patch _ _ (fun j hj => by rw [← entry.contiguous _ allowed j hj]; exact entry.ordinary _ allowed j hj)).put .PC _ rfl),
    (entry.patchLoaded here.loaded allowed v).memory (stored_mem a v),
    (read_put _ _ _).trans (congrArg some (next_pc _ _ _ adjacent))⟩

theorem slot_permitted (c : Call) (i : Fin 6) : c.writable (c.slot i.val) :=
  .inr ⟨i, rfl⟩

theorem slot_read (c : Call) (i : Fin 6) : c.readable (c.slot i.val) :=
  .inl ⟨i, rfl⟩

theorem slot_loan {c : Call} {p : Placement} {s : Machine} (e : Entry c p s) (i : Fin 6) :
    ∃ r ∈ c.regions, Span r (c.slot i.val) 8 :=
  ⟨c.frame, by simp [Call.regions], slotSpan (e.valid c.frame (by simp [Call.regions])) i⟩

theorem register_chain {c : Call} {p : Placement} {i : Fin 27} {s t : Machine} {es : List Observation} {u : Machine}
    (step : ClosedStep c p i s t) (rest : ClosedRun c p t es u) :
    ClosedRun c p s (wrapperEvent c i :: es) u :=
  .next (fun writes safe => step.edge writes safe) rest

theorem entrySite {c : Call} {p : Placement} {s : Machine} (e : Entry c p s) : AtSite c p s s 0 := by
  refine ⟨Stable.refl p s, ⟨e.wrapper, e.flagsImage, e.topicImage⟩, ?_⟩
  change s.regs.get? .PC = some (c.base + 0#64)
  rw [BitVec.add_zero]
  exact e.pc

theorem read12 (m : Machine) (v : Address) (live : m.regs.get? .x12 = some v) :
    (rX_bits (.Regidx 12)).run m = .ok v m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x12 _ live] <;>
    exact run_read m .x12 _ live


def prefixMemory (c : Call) (p : Placement) (s : Machine) : Machine :=
  let link := patchWord s (p.physical (c.slot 0)) c.stop
  let state := patchWord link (p.physical (c.slot 1)) c.state
  let query := patchWord state (p.physical (c.slot 2)) c.query
  patchWord query (p.physical (c.slot 3)) c.output

def enterFlags (base : Address) (s : Machine) : Machine :=
  put (put (put (prepare base 6 s) .nextPC (flagsEntry base)) .x1
    (flagsResume base)) .PC (flagsEntry base)

private theorem flags_call_edge {c : Call} {p : Placement} {s t : Machine} (e : Entry c p s)
    (scene : AtSite c p s t 6) :
    ClosedStep c p 6 t (enterFlags c.base t) := by
  refine ⟨rfl, ?_⟩
  intro writes safe
  let u := applyPeerWrites t writes
  let m := prepare c.base 6 u
  have stable := scene.stable.trans (Stable.peers t writes (fun w member => (safe w member).1))
  have loaded := scene.loaded.peers e writes safe
  have pc : u.regs.get? .PC = some (sitePC c.base 6) := by
    simpa only [u, applyPeerWrites_regs] using scene.pc
  have atPC : m.regs.get? .PC = some (sitePC c.base 6) := (prepare_read (by decide)).trans pc
  have profile := e.profile m (stable.put .nextPC (sequential c.base 6) rfl)
  have target : sitePC c.base 6 + (-188#21).signExtend 64 = flagsEntry c.base := by
    unfold sitePC flagsEntry
    rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  have aligned : Sail.BitVec.access (flagsEntry c.base) 0 = 0#1 :=
    halfword_aligned_of_toNat (flagsEntry c.base) e.flagsEven
  have jump := MplexHeader.RISCV64.execute_call m (sitePC c.base 6) (sequential c.base 6)
    (-188#21) atPC (read_put _ _ _) (target.symm ▸ aligned) profile.1
  have resume : sequential c.base 6 = flagsResume c.base := by
    unfold sequential sitePC flagsResume
    rw [BitVec.add_assoc]
    rfl
  rw [target, resume] at jump
  have effect : (QEvent.RISCV64.executeScalar (siteAt 6).scalar).run m =
      .ok (.Retire_Success ()) (put (put m .nextPC (flagsEntry c.base)) .x1 (flagsResume c.base)) := jump
  have atNext : (put (put m .nextPC (flagsEntry c.base)) .x1 (flagsResume c.base)).regs.get? .nextPC =
      some (flagsEntry c.base) := (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have ran := (e.ready stable loaded 6 pc).retire effect _ atNext
  simpa only [u, m, enterFlags, prepare, put_peers] using ran

structure FlagsReady (c : Call) (p : Placement) (s t : Machine) : Prop where
  ran : ClosedRun c p s (([0,1,2,3,4,5,6] : List (Fin 27)).map (wrapperEvent c)) t
  stable : Stable p s t
  loaded : Loaded c p t
  pc : t.regs.get? .PC = some (flagsEntry c.base)
  state : t.regs.get? .x10 = some c.state
  query : t.regs.get? .x11 = some c.query
  output : t.regs.get? .x12 = some (c.slot 4)
  sp : t.regs.get? .x2 = some c.frameBase
  link : t.regs.get? .x1 = some (flagsResume c.base)
  memory : t.mem = (prefixMemory c p s).mem

theorem prefix_run {c : Call} {p : Placement} {s : Machine} (e : Entry c p s) :
    ∃ t, FlagsReady c p s t := by
  have start := entrySite e
  have aligned := frame_aligned e.stackAligned e.stackFits
  let a1 := advanceRegister c.base 0 s .x2 c.frameBase
  have step0 : ClosedStep c p 0 s a1 := by
    apply ClosedStep.writeRegister e start.stable start.loaded 0 start.pc .x2 c.frameBase (by decide) rfl
    intro m same
    change (execute_ITYPE (-48#12) (.Regidx 2) (.Regidx 2) .ADDI).run m = _
    have fact := MplexHeader.RISCV64.execute_stack_adjust m c.stack (-48#12)
      (read_prepared (base := c.base) (i := 0) (s := s) same (by decide) e.stackReg)
    have adjust : c.stack + (-48#12).signExtend 64 = c.frameBase := by
      change c.stack + (-48#64) = c.stack - 48#64
      rw [BitVec.sub_eq_add_neg]
    exact fact.trans (congrArg (fun x => EStateM.Result.ok (ExecutionResult.Retire_Success ()) (put m .x2 x)) adjust)
  have scene1 : AtSite c p s a1 1 := start.register .x2 c.frameBase rfl rfl
  have sp1 : a1.regs.get? .x2 = some c.frameBase := updated _ (by decide)
  have reg1a1 : a1.regs.get? .x1 = some c.stop := (unchanged (i := 0) (r := .x2) c.frameBase (by decide) (by decide) (by decide)).trans e.link
  have reg10a1 : a1.regs.get? .x10 = some c.state := (unchanged (i := 0) (r := .x2) c.frameBase (by decide) (by decide) (by decide)).trans e.stateArg
  have reg11a1 : a1.regs.get? .x11 = some c.query := (unchanged (i := 0) (r := .x2) c.frameBase (by decide) (by decide) (by decide)).trans e.queryArg
  have reg12a1 : a1.regs.get? .x12 = some c.output := (unchanged (i := 0) (r := .x2) c.frameBase (by decide) (by decide) (by decide)).trans e.outputArg
  let a2 := storeAdvanced p c.base 1 a1 (c.slot 0) c.stop
  have step1 : ClosedStep c p 1 a1 a2 := by
    apply ClosedStep.store e scene1.stable scene1.loaded 1 scene1.pc
      (.Regidx 1) (.Regidx 2) 0 rfl c.frameBase (c.slot 0) rfl
      (slot_permitted c 0) (stack_slot c 0 aligned) c.stop
    · intro m same
      exact read2 m _ (read_prepared (base := c.base) (i := 1) (s := a1) same (by decide) sp1)
    · intro m same
      exact read1 m _ (read_prepared (base := c.base) (i := 1) (s := a1) same (by decide) reg1a1)
    · change Observation.mk _ _ ((a1.regs.get? .x2).map fun a => (true, a, 8)) = _
      rw [sp1]
      simp [wrapperEvent, Call.slot, BitVec.add_zero]
  have scene2 : AtSite c p s a2 2 := scene1.store e _ _ (slot_permitted c 0) rfl
  have sp2 : a2.regs.get? .x2 = some c.frameBase :=
    (stored_reg (i := 1) (r := .x2) _ _ (by decide) (by decide)).trans sp1
  have reg10a2 : a2.regs.get? .x10 = some c.state :=
    (stored_reg (i := 1) (r := .x10) _ _ (by decide) (by decide)).trans reg10a1
  have reg11a2 : a2.regs.get? .x11 = some c.query :=
    (stored_reg (i := 1) (r := .x11) _ _ (by decide) (by decide)).trans reg11a1
  have reg12a2 : a2.regs.get? .x12 = some c.output :=
    (stored_reg (i := 1) (r := .x12) _ _ (by decide) (by decide)).trans reg12a1
  let a3 := storeAdvanced p c.base 2 a2 (c.slot 1) c.state
  have step2 : ClosedStep c p 2 a2 a3 := by
    apply ClosedStep.store e scene2.stable scene2.loaded 2 scene2.pc
      (.Regidx 10) (.Regidx 2) 8 rfl c.frameBase (c.slot 1) rfl
      (slot_permitted c 1) (stack_slot c 1 aligned) c.state
    · intro m same
      exact read2 m _ (read_prepared (base := c.base) (i := 2) (s := a2) same (by decide) sp2)
    · intro m same
      exact read10 m _ (read_prepared (base := c.base) (i := 2) (s := a2) same (by decide) reg10a2)
    · change Observation.mk _ _ ((a2.regs.get? .x2).map fun a => (true, a + 8#64, 8)) = _
      rw [sp2]
      rfl
  have scene3 : AtSite c p s a3 3 := scene2.store e _ _ (slot_permitted c 1) rfl
  have sp3 : a3.regs.get? .x2 = some c.frameBase :=
    (stored_reg (i := 2) (r := .x2) _ _ (by decide) (by decide)).trans sp2
  have reg10a3 : a3.regs.get? .x10 = some c.state :=
    (stored_reg (i := 2) (r := .x10) _ _ (by decide) (by decide)).trans reg10a2
  have reg11a3 : a3.regs.get? .x11 = some c.query :=
    (stored_reg (i := 2) (r := .x11) _ _ (by decide) (by decide)).trans reg11a2
  have reg12a3 : a3.regs.get? .x12 = some c.output :=
    (stored_reg (i := 2) (r := .x12) _ _ (by decide) (by decide)).trans reg12a2
  let a4 := storeAdvanced p c.base 3 a3 (c.slot 2) c.query
  have step3 : ClosedStep c p 3 a3 a4 := by
    apply ClosedStep.store e scene3.stable scene3.loaded 3 scene3.pc
      (.Regidx 11) (.Regidx 2) 16 rfl c.frameBase (c.slot 2) rfl
      (slot_permitted c 2) (stack_slot c 2 aligned) c.query
    · intro m same
      exact read2 m _ (read_prepared (base := c.base) (i := 3) (s := a3) same (by decide) sp3)
    · intro m same
      exact read11 m _ (read_prepared (base := c.base) (i := 3) (s := a3) same (by decide) reg11a3)
    · change Observation.mk _ _ ((a3.regs.get? .x2).map fun a => (true, a + 16#64, 8)) = _
      rw [sp3]
      rfl
  have scene4 : AtSite c p s a4 4 := scene3.store e _ _ (slot_permitted c 2) rfl
  have sp4 : a4.regs.get? .x2 = some c.frameBase :=
    (stored_reg (i := 3) (r := .x2) _ _ (by decide) (by decide)).trans sp3
  have reg10a4 : a4.regs.get? .x10 = some c.state :=
    (stored_reg (i := 3) (r := .x10) _ _ (by decide) (by decide)).trans reg10a3
  have reg11a4 : a4.regs.get? .x11 = some c.query :=
    (stored_reg (i := 3) (r := .x11) _ _ (by decide) (by decide)).trans reg11a3
  have reg12a4 : a4.regs.get? .x12 = some c.output :=
    (stored_reg (i := 3) (r := .x12) _ _ (by decide) (by decide)).trans reg12a3
  let a5 := storeAdvanced p c.base 4 a4 (c.slot 3) c.output
  have step4 : ClosedStep c p 4 a4 a5 := by
    apply ClosedStep.store e scene4.stable scene4.loaded 4 scene4.pc
      (.Regidx 12) (.Regidx 2) 24 rfl c.frameBase (c.slot 3) rfl
      (slot_permitted c 3) (stack_slot c 3 aligned) c.output
    · intro m same
      exact read2 m _ (read_prepared (base := c.base) (i := 4) (s := a4) same (by decide) sp4)
    · intro m same
      exact read12 m _ (read_prepared (base := c.base) (i := 4) (s := a4) same (by decide) reg12a4)
    · change Observation.mk _ _ ((a4.regs.get? .x2).map fun a => (true, a + 24#64, 8)) = _
      rw [sp4]
      rfl
  have scene5 : AtSite c p s a5 5 := scene4.store e _ _ (slot_permitted c 3) rfl
  have sp5 : a5.regs.get? .x2 = some c.frameBase :=
    (stored_reg (i := 4) (r := .x2) _ _ (by decide) (by decide)).trans sp4
  have reg10a5 : a5.regs.get? .x10 = some c.state :=
    (stored_reg (i := 4) (r := .x10) _ _ (by decide) (by decide)).trans reg10a4
  have reg11a5 : a5.regs.get? .x11 = some c.query :=
    (stored_reg (i := 4) (r := .x11) _ _ (by decide) (by decide)).trans reg11a4

  let a6 := advanceRegister c.base 5 a5 .x12 (c.slot 4)
  have step5 : ClosedStep c p 5 a5 a6 := by
    apply ClosedStep.writeRegister e scene5.stable scene5.loaded 5 scene5.pc .x12 (c.slot 4) (by decide) rfl
    intro m same
    change (execute_ITYPE 32 (.Regidx 2) (.Regidx 12) .ADDI).run m = _
    exact execute_addi m _ (.Regidx 2) (.Regidx 12) 32 c.frameBase
      (read2 m _ (read_prepared (base := c.base) (i := 5) (s := a5) same (by decide) sp5)) rfl
  have scene6 : AtSite c p s a6 6 := scene5.register .x12 (c.slot 4) rfl rfl
  let t := enterFlags c.base a6
  have step6 := flags_call_edge e scene6
  have still : Stable p s t := (((scene6.stable.put .nextPC _ rfl).put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl
  have keep (r : Register) (hpc : r ≠ .PC) (hlink : r ≠ .x1) (hnext : r ≠ .nextPC) :
      t.regs.get? r = a6.regs.get? r :=
    (read_put_other _ _ _ _ hpc).trans ((read_put_other _ _ _ _ hlink).trans
      ((read_put_other _ _ _ _ hnext).trans (prepare_read hnext)))
  refine ⟨t, ?_, still, scene6.loaded.memory rfl, read_put _ _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact register_chain step0 (register_chain step1 (register_chain step2
      (register_chain step3 (register_chain step4 (register_chain step5 (register_chain step6 (.done t)))))))
  · exact (keep .x10 (by decide) (by decide) (by decide)).trans
      ((unchanged (i := 5) (r := .x12) _ (by decide) (by decide) (by decide)).trans reg10a5)
  · exact (keep .x11 (by decide) (by decide) (by decide)).trans
      ((unchanged (i := 5) (r := .x12) _ (by decide) (by decide) (by decide)).trans reg11a5)
  · exact (keep .x12 (by decide) (by decide) (by decide)).trans (updated _ (by decide))
  · exact (keep .x2 (by decide) (by decide) (by decide)).trans
      ((unchanged (i := 5) (r := .x12) _ (by decide) (by decide) (by decide)).trans sp5)
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · rfl

end Libp2p.SendsPartial.RISCV64
