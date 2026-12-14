import Proofs.QCloseRISCV64Locality

namespace Libp2p.QClose.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation applyPeerWrites_regs put_peers)
open VarintLength.RISCV64 (applyPeerWrites patchWord patchWord_mem_congr)
open ShellSize.RISCV64 (execute_addi)

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

theorem next_pc (base : Address) (i j : Fin 21)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    sequential base i = sitePC base j := by
  unfold sequential sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, adjacent]

theorem updated {base : Address} {i : Fin 21} {s : Machine} {r : Register}
    (v : RegisterType r) (noPC : r ≠ .PC) :
    (advanceRegister base i s r v).regs.get? r = some v :=
  (read_put_other _ _ _ _ noPC).trans (read_put _ _ _)

theorem unchanged {base : Address} {i : Fin 21} {s : Machine} {r other : Register}
    (v : RegisterType r) (noPC : other ≠ .PC) (noNext : other ≠ .nextPC) (different : other ≠ r) :
    (advanceRegister base i s r v).regs.get? other = s.regs.get? other :=
  (read_put_other _ _ _ _ noPC).trans ((read_put_other _ _ _ _ different).trans (prepare_read noNext))

theorem stored_reg {p : Mapping} {base : Address} {i : Fin 21} {s : Machine} {r : Register}
    (a v : Address) (noPC : r ≠ .PC) (noNext : r ≠ .nextPC) :
    (storeAdvanced p base i s a v).regs.get? r = s.regs.get? r :=
  (read_put_other _ _ _ _ noPC).trans (prepare_read noNext)

theorem stored_mem {p : Mapping} {base : Address} {i : Fin 21} {s : Machine} (a v : Address) :
    (storeAdvanced p base i s a v).mem = (patchWord s (p.physical a) v).mem :=
  patchWord_mem_congr _ _ _ _ rfl

theorem read_prepared {base : Address} {i : Fin 21} {s m : Machine} {r : Register} {v : RegisterType r}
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

structure AtSite (c : Call) (p : Mapping) (before s : Machine) (i : Fin 21) : Prop where
  stable : Stable p before s
  loaded : Loaded c p s
  pc : s.regs.get? .PC = some (sitePC c.base i)

theorem AtSite.register {c : Call} {p : Mapping} {before s : Machine} {i j : Fin 21}
    (here : AtSite c p before s i) (r : Register) (v : RegisterType r)
    (allowed : volatile r = true)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    AtSite c p before (advanceRegister c.base i s r v) j :=
  ⟨advance_stable here.stable _ _ _ _ allowed, here.loaded.memory rfl,
    (read_put _ _ _).trans (congrArg some (next_pc _ _ _ adjacent))⟩

theorem AtSite.store {c : Call} {p : Mapping} {before s : Machine} {i j : Fin 21}
    (entry : Entry c p before) (here : AtSite c p before s i) (a v : Address)
    (allowed : c.writable a)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    AtSite c p before (storeAdvanced p c.base i s a v) j :=
  ⟨(((here.stable.put .nextPC _ rfl).patch _ _ (entry.ordinary _ allowed)).put .PC _ rfl),
    (entry.patchLoaded here.loaded allowed v).memory (stored_mem a v),
    (read_put _ _ _).trans (congrArg some (next_pc _ _ _ adjacent))⟩

theorem slot_permitted (c : Call) (i : Fin 6) : c.writable (c.slot ((8 : Nat) * i.val)) :=
  .inl ⟨i, rfl⟩

theorem slot_read (c : Call) (i : Fin 6) : c.readable (c.slot ((8 : Nat) * i.val)) :=
  .inl ⟨i, rfl⟩

theorem slot_loan {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s) (i : Fin 6) :
    ∃ r ∈ c.regions, Span r (c.slot ((8 : Nat) * i.val)) 8 :=
  ⟨c.frame, by simp [Call.regions], slotSpan e.frameValid _ (by have := i.isLt; omega)⟩

theorem register_chain {c : Call} {p : Mapping} {i : Fin 21} {s t : Machine} {es : List Observation} {u : Machine}
    (step : ClosedStep c p i s t) (rest : ClosedRun c p t es u) :
    ClosedRun c p s (wrapperEvent c i :: es) u :=
  .next (fun writes safe => step.edge writes safe) rest

theorem entrySite {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s) : AtSite c p s s 0 := by
  refine ⟨Stable.refl p s, ⟨e.wrapper, e.leafImage⟩, ?_⟩
  change s.regs.get? .PC = some (c.base + 0#64)
  rw [BitVec.add_zero]
  exact e.pc

private theorem callEdge {c : Call} {p : Mapping} {s t : Machine} (e : Entry c p s)
    (scene : AtSite c p s t 11) :
    ClosedStep c p 11 t (enterLeaf c.base t) := by
  refine ⟨rfl, ?_⟩
  intro writes safe
  let u := applyPeerWrites t writes
  let m := prepare c.base 11 u
  have stable := scene.stable.trans (Stable.peers t writes (fun w member => (safe w member).1))
  have loaded := scene.loaded.peers e writes safe
  have pc : u.regs.get? .PC = some (sitePC c.base 11) := by
    simpa only [u, applyPeerWrites_regs] using scene.pc
  have atPC : m.regs.get? .PC = some (sitePC c.base 11) := (prepare_read (by decide)).trans pc
  have decode := e.profile m (stable.put .nextPC (sequential c.base 11) rfl)
  have target : sitePC c.base 11 + (-90#21).signExtend 64 = callee c.base := call_target c.base
  have jump := MplexHeader.RISCV64.execute_call m (sitePC c.base 11) (sequential c.base 11)
    (-90#21) atPC (read_put _ _ _) (target.symm ▸ e.leafTarget) decode.compressed
  rw [target] at jump
  have effect : (QEvent.RISCV64.executeScalar (siteAt 11).scalar).run m =
      .ok (.Retire_Success ()) (put (put m .nextPC (callee c.base)) .x1 (sequential c.base 11)) := jump
  have atNext : (put (put m .nextPC (callee c.base)) .x1 (sequential c.base 11)).regs.get? .nextPC =
      some (callee c.base) := (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have ran := (e.ready stable loaded 11 pc).retire effect _ atNext
  simpa only [u, m, enterLeaf, prepare, put_peers] using ran

structure CallReady (c : Call) (p : Mapping) (s t : Machine) : Prop where
  ran : ClosedRun c p s (prefixTrace c) t
  stable : Stable p s t
  loaded : Loaded c p t
  pc : t.regs.get? .PC = some (callee c.base)
  state : t.regs.get? .x10 = some c.events
  input : t.regs.get? .x11 = some (c.slot 8)
  out : t.regs.get? .x12 = some (c.slot 24)
  sp : t.regs.get? .x2 = some c.frameBase
  link : t.regs.get? .x1 = some (sequential c.base 11)
  memory : t.mem = (stackWrites c p s).mem

theorem setup_run {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s) :
    ∃ t, CallReady c p s t := by
  have start := entrySite e
  have aligned := frame_aligned e.stackAligned e.stackFits
  let t1 := advanceRegister c.base 0 s .x2 c.frameBase
  have step0 : ClosedStep c p 0 s t1 := by
    apply ClosedStep.writeRegister e start.stable start.loaded 0 start.pc .x2 c.frameBase (by decide) rfl
    intro m same
    change (execute_ITYPE (-48#12) (.Regidx 2) (.Regidx 2) .ADDI).run m = _
    have fact := MplexHeader.RISCV64.execute_stack_adjust m c.stack (-48#12)
      (read_prepared (base := c.base) (i := 0) (s := s) same (by decide) e.stackReg)
    have adjust : c.stack + (-48#12).signExtend 64 = c.frameBase := by
      change c.stack + (-48#64) = c.stack - 48#64
      rw [BitVec.sub_eq_add_neg]
    exact fact.trans (congrArg (fun x => EStateM.Result.ok (ExecutionResult.Retire_Success ()) (put m .x2 x)) adjust)
  have scene1 : AtSite c p s t1 1 := start.register .x2 c.frameBase rfl rfl
  have sp1 : t1.regs.get? .x2 = some c.frameBase := updated _ (by decide)
  have oldLink : t1.regs.get? .x1 = some c.returnPC :=
    (unchanged (base := c.base) (i := 0) (s := s) (r := .x2) (other := .x1) c.frameBase (by decide) (by decide) (by decide)).trans e.link
  have oldInput : t1.regs.get? .x11 = some c.input :=
    (unchanged (base := c.base) (i := 0) (s := s) (r := .x2) (other := .x11) c.frameBase (by decide) (by decide) (by decide)).trans e.connectionArg
  have oldState : t1.regs.get? .x10 = some c.events :=
    (unchanged (base := c.base) (i := 0) (s := s) (r := .x2) (other := .x10) c.frameBase (by decide) (by decide) (by decide)).trans e.stateArg
  let t2 := storeAdvanced p c.base 1 t1 (c.slot 0) c.returnPC
  have step1 : ClosedStep c p 1 t1 t2 := by
    apply ClosedStep.store e scene1.stable scene1.loaded 1 scene1.pc (.Regidx 1) (.Regidx 2) 0 rfl
      c.frameBase (c.slot 0) rfl (slot_permitted c 0) (stack_slot c 0 (by decide) aligned) c.returnPC
    · intro m same
      exact read2 m _ (read_prepared (base := c.base) (i := 1) (s := t1) same (by decide) sp1)
    · intro m same
      exact read1 m _ (read_prepared (base := c.base) (i := 1) (s := t1) same (by decide) oldLink)
    · change Observation.mk _ _ ((t1.regs.get? .x2).map fun p => (true,p,8)) = _
      rw [sp1]
      simp [wrapperEvent, Call.slot, BitVec.add_zero]
  have scene2 : AtSite c p s t2 2 := scene1.store e _ _ (slot_permitted c 0) rfl
  have sp2 : t2.regs.get? .x2 = some c.frameBase :=
    (stored_reg (p := p) (base := c.base) (i := 1) (s := t1) (r := .x2) (c.slot 0) c.returnPC (by decide) (by decide)).trans sp1
  have input2 : t2.regs.get? .x11 = some c.input :=
    (stored_reg (p := p) (base := c.base) (i := 1) (s := t1) (r := .x11) (c.slot 0) c.returnPC (by decide) (by decide)).trans oldInput
  have state2 : t2.regs.get? .x10 = some c.events :=
    (stored_reg (p := p) (base := c.base) (i := 1) (s := t1) (r := .x10) (c.slot 0) c.returnPC (by decide) (by decide)).trans oldState
  have argUnchanged : mappedBytes (p.view t2) c.input 8 = c.request.connection := by
    have safe : ∀ i < 8, ∀ j < 8,
        p.physical (c.input + BitVec.ofNat 64 i) ≠ p.physical (c.slot 0 + BitVec.ofNat 64 j) := by
      intro i hi j hj eq
      have input : c.arg.Contains (c.input + BitVec.ofNat 64 i) :=
        VarintLength.RISCV64.region_contains_offset _ e.inputValid i hi
      exact e.frameInput _ (slotSpan e.frameValid 0 (by decide) j hj) _ input eq.symm
    have mem : p.view t2 = p.view (patchWord t1 (p.physical (c.slot 0)) c.returnPC) := by
      have eq : t2.mem = (patchWord t1 (p.physical (c.slot 0)) c.returnPC).mem :=
        stored_mem (p := p) (base := c.base) (i := 1) (s := t1) (c.slot 0) c.returnPC
      simp only [Discv5.RISCV64.LinuxRAM.Placement.view, eq]
    exact (congrArg (fun m => mappedBytes m c.input 8) mem).trans
      ((e.unchanged (t := t1) (slot_permitted c 0) c.returnPC safe).trans e.connectionWord)
  let t3 := advanceRegister c.base 2 t2 .x5 c.request.connection
  have step2 : ClosedStep c p 2 t2 t3 := by
    apply ClosedStep.load e scene2.stable scene2.loaded 2 scene2.pc .x5 c.request.connection id (by decide)
      (.Regidx 11) (.Regidx 5) 0 rfl c.input c.input (BitVec.add_zero _) (.inr (.inl rfl))
      e.inputAligned argUnchanged
    · exact ⟨c.arg, by simp [Call.regions], fun i bound =>
        VarintLength.RISCV64.region_contains_offset _ e.inputValid i bound⟩
    · intro m same
      exact read11 m _ (read_prepared (base := c.base) (i := 2) (s := t2) same (by decide) input2)
    · intro m
      rfl
    · change Observation.mk _ _ ((t2.regs.get? .x11).map fun p => (false,p,8)) = _
      rw [input2]
      rfl
  have scene3 : AtSite c p s t3 3 := scene2.register .x5 c.request.connection rfl rfl
  have sp3 : t3.regs.get? .x2 = some c.frameBase :=
    (unchanged (base := c.base) (i := 2) (s := t2) (r := .x5) (other := .x2) c.request.connection (by decide) (by decide) (by decide)).trans sp2
  have state3 : t3.regs.get? .x10 = some c.events :=
    (unchanged (base := c.base) (i := 2) (s := t2) (r := .x5) (other := .x10) c.request.connection (by decide) (by decide) (by decide)).trans state2
  have in3 : t3.regs.get? .x5 = some c.request.connection := updated _ (by decide)
  let t4 := storeAdvanced p c.base 3 t3 (c.slot 32) (c.events)
  have step3 : ClosedStep c p 3 t3 t4 := by
    apply ClosedStep.store e scene3.stable scene3.loaded 3 scene3.pc (.Regidx 10) (.Regidx 2) 32 rfl
      c.frameBase (c.slot 32) rfl (slot_permitted c 4) (stack_slot c 32 (by decide) aligned) (c.events)
    · intro m same
      exact read2 m _ (read_prepared (base := c.base) (i := 3) (s := t3) same (by decide) sp3)
    · intro m same
      exact read10 m _ (read_prepared (base := c.base) (i := 3) (s := t3) same (by decide) state3)
    · change Observation.mk _ _ ((t3.regs.get? .x2).map fun p => (true,p+32#64,8)) = _
      rw [sp3]
      rfl
  have scene4 : AtSite c p s t4 4 := scene3.store e _ _ (slot_permitted c 4) rfl
  have sp4 : t4.regs.get? .x2 = some (c.frameBase) :=
    (stored_reg (p := p) (base := c.base) (i := 3) (s := t3) (r := .x2) (c.slot 32) (c.events) (by decide) (by decide)).trans sp3
  have state4 : t4.regs.get? .x10 = some (c.events) :=
    (stored_reg (p := p) (base := c.base) (i := 3) (s := t3) (r := .x10) (c.slot 32) (c.events) (by decide) (by decide)).trans state3
  have in4 : t4.regs.get? .x5 = some (c.request.connection) :=
    (stored_reg (p := p) (base := c.base) (i := 3) (s := t3) (r := .x5) (c.slot 32) (c.events) (by decide) (by decide)).trans in3
  let t5 := storeAdvanced p c.base 4 t4 (c.slot 40) (c.request.connection)
  have step4 : ClosedStep c p 4 t4 t5 := by
    apply ClosedStep.store e scene4.stable scene4.loaded 4 scene4.pc (.Regidx 5) (.Regidx 2) 40 rfl
      c.frameBase (c.slot 40) rfl (slot_permitted c 5) (stack_slot c 40 (by decide) aligned) (c.request.connection)
    · intro m same
      exact read2 m _ (read_prepared (base := c.base) (i := 4) (s := t4) same (by decide) sp4)
    · intro m same
      exact read5 m _ (read_prepared (base := c.base) (i := 4) (s := t4) same (by decide) in4)
    · change Observation.mk _ _ ((t4.regs.get? .x2).map fun p => (true,p+40#64,8)) = _
      rw [sp4]
      rfl
  have scene5 : AtSite c p s t5 5 := scene4.store e _ _ (slot_permitted c 5) rfl
  have sp5 : t5.regs.get? .x2 = some (c.frameBase) :=
    (stored_reg (p := p) (base := c.base) (i := 4) (s := t4) (r := .x2) (c.slot 40) (c.request.connection) (by decide) (by decide)).trans sp4
  have state5 : t5.regs.get? .x10 = some (c.events) :=
    (stored_reg (p := p) (base := c.base) (i := 4) (s := t4) (r := .x10) (c.slot 40) (c.request.connection) (by decide) (by decide)).trans state4
  let t6 := advanceRegister c.base 5 t5 .x5 (kind)
  have step5 : ClosedStep c p 5 t5 t6 := by
    apply ClosedStep.writeRegister e scene5.stable scene5.loaded 5 scene5.pc .x5 (kind) (by decide) rfl
    intro m _; rfl
  have scene6 : AtSite c p s t6 6 := scene5.register .x5 (kind) rfl rfl
  have sp6 : t6.regs.get? .x2 = some (c.frameBase) :=
    (unchanged (base := c.base) (i := 5) (s := t5) (r := .x5) (other := .x2) (kind) (by decide) (by decide) (by decide)).trans sp5
  have state6 : t6.regs.get? .x10 = some (c.events) :=
    (unchanged (base := c.base) (i := 5) (s := t5) (r := .x5) (other := .x10) (kind) (by decide) (by decide) (by decide)).trans state5
  have kind6 : t6.regs.get? .x5 = some kind := updated _ (by decide)
  let t7 := advanceRegister c.base 6 t6 .x6 (BitVec.ofNat 64 size)
  have step6 : ClosedStep c p 6 t6 t7 := by
    apply ClosedStep.writeRegister e scene6.stable scene6.loaded 6 scene6.pc .x6 (BitVec.ofNat 64 size) (by decide) rfl
    intro m _; rfl
  have scene7 : AtSite c p s t7 7 := scene6.register .x6 (BitVec.ofNat 64 size) rfl rfl
  have sp7 : t7.regs.get? .x2 = some (c.frameBase) :=
    (unchanged (base := c.base) (i := 6) (s := t6) (r := .x6) (other := .x2) (BitVec.ofNat 64 size) (by decide) (by decide) (by decide)).trans sp6
  have state7 : t7.regs.get? .x10 = some (c.events) :=
    (unchanged (base := c.base) (i := 6) (s := t6) (r := .x6) (other := .x10) (BitVec.ofNat 64 size) (by decide) (by decide) (by decide)).trans state6
  have kind7 : t7.regs.get? .x5 = some (kind) :=
    (unchanged (base := c.base) (i := 6) (s := t6) (r := .x6) (other := .x5) (BitVec.ofNat 64 size) (by decide) (by decide) (by decide)).trans kind6
  have size7 : t7.regs.get? .x6 = some (BitVec.ofNat 64 size) := updated _ (by decide)
  let t8 := storeAdvanced p c.base 7 t7 (c.slot 8) (kind)
  have step7 : ClosedStep c p 7 t7 t8 := by
    apply ClosedStep.store e scene7.stable scene7.loaded 7 scene7.pc (.Regidx 5) (.Regidx 2) 8 rfl
      c.frameBase (c.slot 8) rfl (slot_permitted c 1) (stack_slot c 8 (by decide) aligned) (kind)
    · intro m same
      exact read2 m _ (read_prepared (base := c.base) (i := 7) (s := t7) same (by decide) sp7)
    · intro m same
      exact read5 m _ (read_prepared (base := c.base) (i := 7) (s := t7) same (by decide) kind7)
    · change Observation.mk _ _ ((t7.regs.get? .x2).map fun p => (true,p+8#64,8)) = _
      rw [sp7]
      rfl
  have scene8 : AtSite c p s t8 8 := scene7.store e _ _ (slot_permitted c 1) rfl
  have sp8 : t8.regs.get? .x2 = some (c.frameBase) :=
    (stored_reg (p := p) (base := c.base) (i := 7) (s := t7) (r := .x2) (c.slot 8) (kind) (by decide) (by decide)).trans sp7
  have state8 : t8.regs.get? .x10 = some (c.events) :=
    (stored_reg (p := p) (base := c.base) (i := 7) (s := t7) (r := .x10) (c.slot 8) (kind) (by decide) (by decide)).trans state7
  have size8 : t8.regs.get? .x6 = some (BitVec.ofNat 64 size) :=
    (stored_reg (p := p) (base := c.base) (i := 7) (s := t7) (r := .x6) (c.slot 8) (kind) (by decide) (by decide)).trans size7
  let t9 := storeAdvanced p c.base 8 t8 (c.slot 16) (BitVec.ofNat 64 size)
  have step8 : ClosedStep c p 8 t8 t9 := by
    apply ClosedStep.store e scene8.stable scene8.loaded 8 scene8.pc (.Regidx 6) (.Regidx 2) 16 rfl
      c.frameBase (c.slot 16) rfl (slot_permitted c 2) (stack_slot c 16 (by decide) aligned) (BitVec.ofNat 64 size)
    · intro m same
      exact read2 m _ (read_prepared (base := c.base) (i := 8) (s := t8) same (by decide) sp8)
    · intro m same
      exact read6 m _ (read_prepared (base := c.base) (i := 8) (s := t8) same (by decide) size8)
    · change Observation.mk _ _ ((t8.regs.get? .x2).map fun p => (true,p+16#64,8)) = _
      rw [sp8]
      rfl
  have scene9 : AtSite c p s t9 9 := scene8.store e _ _ (slot_permitted c 2) rfl
  have sp9 : t9.regs.get? .x2 = some (c.frameBase) :=
    (stored_reg (p := p) (base := c.base) (i := 8) (s := t8) (r := .x2) (c.slot 16) (BitVec.ofNat 64 size) (by decide) (by decide)).trans sp8
  have state9 : t9.regs.get? .x10 = some (c.events) :=
    (stored_reg (p := p) (base := c.base) (i := 8) (s := t8) (r := .x10) (c.slot 16) (BitVec.ofNat 64 size) (by decide) (by decide)).trans state8
  let t10 := advanceRegister c.base 9 t9 .x11 (c.slot 8)
  have step9 : ClosedStep c p 9 t9 t10 := by
    apply ClosedStep.writeRegister e scene9.stable scene9.loaded 9 scene9.pc .x11 (c.slot 8) (by decide) rfl
    intro m same
    exact execute_addi m _ (.Regidx 2) (.Regidx 11) 8 c.frameBase
      (read2 m _ (read_prepared (base := c.base) (i := 9) (s := t9) same (by decide) sp9)) rfl
  have scene10 : AtSite c p s t10 10 := scene9.register .x11 (c.slot 8) rfl rfl
  have sp10 : t10.regs.get? .x2 = some (c.frameBase) :=
    (unchanged (base := c.base) (i := 9) (s := t9) (r := .x11) (other := .x2) (c.slot 8) (by decide) (by decide) (by decide)).trans sp9
  have state10 : t10.regs.get? .x10 = some (c.events) :=
    (unchanged (base := c.base) (i := 9) (s := t9) (r := .x11) (other := .x10) (c.slot 8) (by decide) (by decide) (by decide)).trans state9
  have request10 : t10.regs.get? .x11 = some (c.slot 8) := updated _ (by decide)
  let t11 := advanceRegister c.base 10 t10 .x12 (c.slot 24)
  have step10 : ClosedStep c p 10 t10 t11 := by
    apply ClosedStep.writeRegister e scene10.stable scene10.loaded 10 scene10.pc .x12 (c.slot 24) (by decide) rfl
    intro m same
    exact execute_addi m _ (.Regidx 2) (.Regidx 12) 24 c.frameBase
      (read2 m _ (read_prepared (base := c.base) (i := 10) (s := t10) same (by decide) sp10)) rfl
  have scene11 : AtSite c p s t11 11 := scene10.register .x12 (c.slot 24) rfl rfl
  have sp11 : t11.regs.get? .x2 = some (c.frameBase) :=
    (unchanged (base := c.base) (i := 10) (s := t10) (r := .x12) (other := .x2) (c.slot 24) (by decide) (by decide) (by decide)).trans sp10
  have state11 : t11.regs.get? .x10 = some (c.events) :=
    (unchanged (base := c.base) (i := 10) (s := t10) (r := .x12) (other := .x10) (c.slot 24) (by decide) (by decide) (by decide)).trans state10
  have request11 : t11.regs.get? .x11 = some (c.slot 8) :=
    (unchanged (base := c.base) (i := 10) (s := t10) (r := .x12) (other := .x11) (c.slot 24) (by decide) (by decide) (by decide)).trans request10
  have out11 : t11.regs.get? .x12 = some (c.slot 24) := updated _ (by decide)
  let t := enterLeaf c.base t11
  have step11 : ClosedStep c p 11 t11 t := callEdge e scene11
  have known (r : Register) (pc : r ≠ .PC) (np : r ≠ .nextPC) (ra : r ≠ .x1) :
      t.regs.get? r = t11.regs.get? r := by
    unfold t enterLeaf
    rw [read_put_other _ _ _ _ pc, read_put_other _ _ _ _ ra, read_put_other _ _ _ _ np,
      prepare_read np]
  refine ⟨t, ⟨?_, (((scene11.stable.put .nextPC _ rfl).put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl,
    scene11.loaded.memory rfl, read_put _ _ _,
    (known .x10 (by decide) (by decide) (by decide)).trans state11,
    (known .x11 (by decide) (by decide) (by decide)).trans request11,
    (known .x12 (by decide) (by decide) (by decide)).trans out11,
    (known .x2 (by decide) (by decide) (by decide)).trans sp11,
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _), ?_⟩⟩
  · exact register_chain step0 (register_chain step1 (register_chain step2 (register_chain step3 (register_chain step4 (register_chain step5 (register_chain step6 (register_chain step7 (register_chain step8 (register_chain step9 (register_chain step10 (register_chain step11 (.done t))))))))))))
  · have m2 : t2.mem = (patchWord s (p.physical (c.slot 0)) c.returnPC).mem :=
      (stored_mem _ _).trans (patchWord_mem_congr _ _ _ _ rfl)
    have m4 : t4.mem = (patchWord (patchWord s (p.physical (c.slot 0)) c.returnPC)
        (p.physical (c.slot 32)) c.events).mem :=
      (stored_mem _ _).trans (patchWord_mem_congr _ _ _ _ m2)
    have m5 : t5.mem = (patchWord (patchWord (patchWord s (p.physical (c.slot 0)) c.returnPC)
        (p.physical (c.slot 32)) c.events) (p.physical (c.slot 40)) c.request.connection).mem :=
      (stored_mem _ _).trans (patchWord_mem_congr _ _ _ _ m4)
    have m8 := (stored_mem (p := p) (base := c.base) (i := 7) (s := t7) (c.slot 8) kind).trans
      (patchWord_mem_congr _ _ _ _ m5)
    exact (stored_mem (p := p) (base := c.base) (i := 8) (s := t8) (c.slot 16) (BitVec.ofNat 64 size)).trans
      (patchWord_mem_congr _ _ _ _ m8)

end Libp2p.QClose.RISCV64
