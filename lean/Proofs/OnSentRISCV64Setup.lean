import Proofs.OnSentRISCV64Locality

namespace Libp2p.OnSent.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation applyPeerWrites_regs put_peers)
open VarintLength.RISCV64 (applyPeerWrites patchWord patchWord_mem_congr)
open ShellSize.RISCV64 (execute_addi)

set_option maxRecDepth 200000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

theorem next_pc (base : Address) (i j : Fin 24)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    sequential base i = sitePC base j := by
  unfold sequential sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, adjacent]

theorem updated {base : Address} {i : Fin 24} {s : Machine} {r : Register}
    (v : RegisterType r) (noPC : r ≠ .PC) :
    (advanceRegister base i s r v).regs.get? r = some v :=
  (read_put_other _ _ _ _ noPC).trans (read_put _ _ _)

theorem unchanged {base : Address} {i : Fin 24} {s : Machine} {r other : Register}
    (v : RegisterType r) (noPC : other ≠ .PC) (noNext : other ≠ .nextPC) (different : other ≠ r) :
    (advanceRegister base i s r v).regs.get? other = s.regs.get? other :=
  (read_put_other _ _ _ _ noPC).trans ((read_put_other _ _ _ _ different).trans (prepare_read noNext))

theorem stored_reg {p : Mapping} {base : Address} {i : Fin 24} {s : Machine} {r : Register}
    (a v : Address) (noPC : r ≠ .PC) (noNext : r ≠ .nextPC) :
    (storeAdvanced p base i s a v).regs.get? r = s.regs.get? r :=
  (read_put_other _ _ _ _ noPC).trans (prepare_read noNext)

theorem stored_mem {p : Mapping} {base : Address} {i : Fin 24} {s : Machine} (a v : Address) :
    (storeAdvanced p base i s a v).mem = (patchWord s (p.physical a) v).mem :=
  patchWord_mem_congr _ _ _ _ rfl

theorem read_prepared {base : Address} {i : Fin 24} {s m : Machine} {r : Register} {v : RegisterType r}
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
    (aligned : c.frameBase.toNat % 8 = 0) : (c.stackWord i).toNat % 8 = 0 :=
  aligned_offset _ i aligned hi

structure AtSite (c : Call) (p : Mapping) (before s : Machine) (i : Fin 24) : Prop where
  stable : Stable p before s
  loaded : Loaded c p s
  pc : s.regs.get? .PC = some (sitePC c.base i)

theorem AtSite.register {c : Call} {p : Mapping} {before s : Machine} {i j : Fin 24}
    (here : AtSite c p before s i) (r : Register) (v : RegisterType r)
    (allowed : volatile r = true)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    AtSite c p before (advanceRegister c.base i s r v) j :=
  ⟨advance_stable here.stable _ _ _ _ allowed, here.loaded.memory rfl,
    (read_put _ _ _).trans (congrArg some (next_pc _ _ _ adjacent))⟩

theorem AtSite.store {c : Call} {p : Mapping} {before s : Machine} {i j : Fin 24}
    (entry : Entry c p before) (here : AtSite c p before s i) (a v : Address)
    (allowed : c.writable p before a)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    AtSite c p before (storeAdvanced p c.base i s a v) j :=
  ⟨(((here.stable.put .nextPC _ rfl).patch _ _ (entry.ordinary _ allowed)).put .PC _ rfl),
    (entry.patchLoaded here.loaded allowed v).memory (stored_mem a v),
    (read_put _ _ _).trans (congrArg some (next_pc _ _ _ adjacent))⟩

theorem slot_permitted (c : Call) (p : Mapping) (s : Machine) (i : Fin 8) : c.writable p s (c.stackWord ((8 : Nat) * i.val)) :=
  .inl ⟨i, rfl⟩

theorem slot_read (c : Call) (i : Fin 8) : c.readable (c.stackWord ((8 : Nat) * i.val)) :=
  .inl ⟨i, rfl⟩

theorem slot_loan {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s) (i : Fin 8) :
    ∃ r ∈ c.regions, Span r (c.stackWord ((8 : Nat) * i.val)) 8 :=
  ⟨c.frame, by simp [Call.regions], frameWordSpan e.frameValid ⟨i, rfl⟩⟩

theorem entrySite {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s) : AtSite c p s s 0 := by
  refine ⟨Stable.refl p s, ⟨e.wrapper, e.lookupImage, e.slotImage⟩, ?_⟩
  change s.regs.get? .PC = some (c.base + 0#64)
  rw [BitVec.add_zero]
  exact e.pc

def enterLookup (base : Address) (s : Machine) : Machine :=
  put (put (put (prepare base 6 s) .nextPC (conn base)) .x1
    (sequential base 6)) .PC (conn base)

theorem enterLookup_reg {base : Address} {s : Machine} {r : Register}
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterLookup base s).regs.get? r = s.regs.get? r :=
  (read_put_other _ _ _ _ pc).trans ((read_put_other _ _ _ _ ra).trans
    ((read_put_other _ _ _ _ next).trans (prepare_read next)))

inductive ClosedPath (c : Call) (p : Mapping) : List Event → Machine → Machine → Prop
  | done (s : Machine) : ClosedPath c p [] s s
  | next (edge : ∀ writes : List Peer, (∀ w ∈ writes, PeerSafe c p w.1) →
      Step c e (applyPeerWrites s writes) (applyPeerWrites t writes)) :
      ClosedPath c p es t u → ClosedPath c p (e :: es) s u

theorem ClosedPath.concat {c : Call} {p : Mapping} {s t u : Machine} {es rest : List Event}
    (first : ClosedPath c p es s t) (last : ClosedRun c p rest t u) :
    ClosedRun c p (es ++ rest) s u := by
  induction first with
  | done => exact last
  | next edge _ ih => exact .next edge (ih last)

theorem register_chain {c : Call} {p : Mapping} {i : Fin 24} {start s t : Machine}
    {es : List Event} {u : Machine} (step : ClosedStep c p start i s t)
    (rest : ClosedPath c p es t u) :
    ClosedPath c p (.wrapper (expected c p start i) :: es) s u :=
  .next (fun writes safe => step.edge writes safe) rest

private theorem callEdge {c : Call} {p : Mapping} {s t : Machine} (e : Entry c p s)
    (scene : AtSite c p s t 6) :
    ClosedStep c p s 6 t (enterLookup c.base t) := by
  refine ⟨wrapper_live e 6 scene.pc, rfl, ?_⟩
  intro writes safe
  let u := applyPeerWrites t writes
  let m := prepare c.base 6 u
  have stable := scene.stable.trans (Stable.peers t writes (fun w member => (safe w member).1))
  have loaded := scene.loaded.peers e writes safe
  have pc : u.regs.get? .PC = some (sitePC c.base 6) := by
    simpa only [u, applyPeerWrites_regs] using scene.pc
  have atPC : m.regs.get? .PC = some (sitePC c.base 6) := (prepare_read (by decide)).trans pc
  have decode := e.wrapperProfile m (stable.put .nextPC (sequential c.base 6) rfl)
  have target : sitePC c.base 6 + (-18508#21).signExtend 64 = conn c.base := call_edge c.base
  have jump := MplexHeader.RISCV64.execute_call m (sitePC c.base 6) (sequential c.base 6)
    (-18508#21) atPC (read_put _ _ _) (target.symm ▸ e.lookupTarget) decode.compressed
  rw [target] at jump
  have effect : (QEvent.RISCV64.executeScalar (siteAt 6).scalar).run m =
      .ok (.Retire_Success ()) (put (put m .nextPC (conn c.base)) .x1 (sequential c.base 6)) := jump
  have atNext : (put (put m .nextPC (conn c.base)) .x1 (sequential c.base 6)).regs.get? .nextPC =
      some (conn c.base) := (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have ran := (e.ready stable loaded 6 pc).retire effect _ atNext
  simpa only [u, m, enterLookup, prepare, put_peers] using ran

structure CallReady (c : Call) (p : Mapping) (s t : Machine) : Prop where
  ran : ClosedPath c p (setupPath.map (fun i => .wrapper (expected c p s i))) s t
  stable : Stable p s t
  loaded : Loaded c p t
  pc : t.regs.get? .PC = some c.lookup.base
  state : t.regs.get? .x10 = some c.node
  input : t.regs.get? .x11 = some (c.input + 16)
  out : t.regs.get? .x12 = some (c.stackWord 48)
  sp : t.regs.get? .x2 = some c.lookup.stack
  link : t.regs.get? .x1 = some (sequential c.base 6)
  memory : t.mem = (patchWord (patchWord (patchWord s
    (p.physical (c.stackWord 56)) c.returnPC) (p.physical (c.stackWord 32)) c.node)
    (p.physical (c.stackWord 40)) c.input).mem

theorem setup_run {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s) :
    ∃ t, CallReady c p s t := by
  have start := entrySite e
  have frameAlign : c.frameBase.toNat % 8 = 0 := by
    change (c.stack - 64#64).toNat % 8 = 0
    rw [BitVec.toNat_sub_of_le e.stackFits]
    change (c.stack.toNat - 64) % 8 = 0
    have := e.stackFits
    have := e.stackAligned
    omega
  let t1 := advanceRegister c.base 0 s .x2 (c.stackWord 32)
  have step0 : ClosedStep c p s 0 s t1 := by
    apply ClosedStep.writeRegister e start.stable start.loaded 0 start.pc .x2 (c.stackWord 32) (by decide) rfl
    intro m same
    change (execute_ITYPE (-32#12) (.Regidx 2) (.Regidx 2) .ADDI).run m = _
    have result := MplexHeader.RISCV64.execute_stack_adjust m c.stack (-32#12)
      (read_prepared (base := c.base) (i := 0) (s := s) same (by decide) e.stackPtr)
    have ptr : c.stack + (-32#12).signExtend 64 = c.stackWord 32 := by
      rw [← frame_address]
      change c.stack + (-32#64) = c.stack - 32#64
      rw [BitVec.sub_eq_add_neg]
    rw [ptr] at result
    exact result
  have at1 : AtSite c p s t1 1 := start.register _ _ rfl rfl
  have sp1 : t1.regs.get? .x2 = some (c.stackWord 32) := updated _ (by decide)
  have ra1 : t1.regs.get? .x1 = some c.returnPC := (unchanged _ (by decide) (by decide) (by decide)).trans e.returnPtr
  have x10₁ : t1.regs.get? .x10 = some c.node := (unchanged _ (by decide) (by decide) (by decide)).trans e.statePtr
  have x11₁ : t1.regs.get? .x11 = some c.input := (unchanged _ (by decide) (by decide) (by decide)).trans e.inputPtr
  have stackDelta (i j : Nat) : c.stackWord i + BitVec.ofNat 64 j = c.stackWord (i+j) := by
    unfold Call.stackWord
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  have saveRA : c.writable p s (c.stackWord 56) := slot_permitted c p s 7
  let t2 := storeAdvanced p c.base 1 t1 (c.stackWord 56) c.returnPC
  have step1 : ClosedStep c p s 1 t1 t2 := by
    apply ClosedStep.store e at1.stable at1.loaded 1 at1.pc (.Regidx 1) (.Regidx 2) 24 rfl
      (c.stackWord 32) (c.stackWord 56) (stackDelta 32 24) saveRA
      (stack_slot c 56 rfl frameAlign) c.returnPC
    · intro m same
      exact read2 m _ (read_prepared same (by decide) sp1)
    · intro m same
      exact read1 m _ (read_prepared same (by decide) ra1)
    · simp only [observed, expected, sp1, Option.map_some]
      change _ = _
      have addr : c.stackWord 32 + 24#64 = c.stackWord 56 := stackDelta 32 24
      exact congrArg (fun a => Handle.RISCV64.Observation.mk _ _ (some (a, (8 : Nat)))) addr
  have at2 : AtSite c p s t2 2 := at1.store e _ _ saveRA rfl
  have sp2 : t2.regs.get? .x2 = some (c.stackWord 32) := (stored_reg _ _ (by decide) (by decide)).trans sp1
  have node2 : t2.regs.get? .x10 = some c.node := (stored_reg _ _ (by decide) (by decide)).trans x10₁
  have input2 : t2.regs.get? .x11 = some c.input := (stored_reg _ _ (by decide) (by decide)).trans x11₁
  let t3 := storeAdvanced p c.base 2 t2 (c.stackWord 32) c.node
  have saveNode : c.writable p s (c.stackWord 32) := slot_permitted c p s 4
  have step2 : ClosedStep c p s 2 t2 t3 := by
    apply ClosedStep.store e at2.stable at2.loaded 2 at2.pc (.Regidx 10) (.Regidx 2) 0 rfl
      (c.stackWord 32) (c.stackWord 32) (BitVec.add_zero _) saveNode
      (stack_slot c 32 rfl frameAlign) c.node
    · intro m same
      exact read2 m _ (read_prepared same (by decide) sp2)
    · intro m same
      exact read10 m _ (read_prepared same (by decide) node2)
    · simp only [observed, expected, sp2, Option.map_some]
  have at3 : AtSite c p s t3 3 := at2.store e _ _ saveNode rfl
  have sp3 : t3.regs.get? .x2 = some (c.stackWord 32) := (stored_reg _ _ (by decide) (by decide)).trans sp2
  have node3 : t3.regs.get? .x10 = some c.node := (stored_reg _ _ (by decide) (by decide)).trans node2
  have input3 : t3.regs.get? .x11 = some c.input := (stored_reg _ _ (by decide) (by decide)).trans input2
  let t4 := storeAdvanced p c.base 3 t3 (c.stackWord 40) c.input
  have saveInput : c.writable p s (c.stackWord 40) := slot_permitted c p s 5
  have step3 : ClosedStep c p s 3 t3 t4 := by
    apply ClosedStep.store e at3.stable at3.loaded 3 at3.pc (.Regidx 11) (.Regidx 2) 8 rfl
      (c.stackWord 32) (c.stackWord 40) (stackDelta 32 8) saveInput
      (stack_slot c 40 rfl frameAlign) c.input
    · intro m same
      exact read2 m _ (read_prepared same (by decide) sp3)
    · intro m same
      exact read11 m _ (read_prepared same (by decide) input3)
    · simp only [observed, expected, sp3, Option.map_some]
      have addr : c.stackWord 32 + 8#64 = c.stackWord 40 := stackDelta 32 8
      exact congrArg (fun a => Handle.RISCV64.Observation.mk _ _ (some (a, (8 : Nat)))) addr
  have at4 : AtSite c p s t4 4 := at3.store e _ _ saveInput rfl
  have sp4 : t4.regs.get? .x2 = some (c.stackWord 32) := (stored_reg _ _ (by decide) (by decide)).trans sp3
  have node4 : t4.regs.get? .x10 = some c.node := (stored_reg _ _ (by decide) (by decide)).trans node3
  have input4 : t4.regs.get? .x11 = some c.input := (stored_reg _ _ (by decide) (by decide)).trans input3
  let t5 := advanceRegister c.base 4 t4 .x11 (c.input + 16)
  have step4 : ClosedStep c p s 4 t4 t5 := by
    apply ClosedStep.writeRegister e at4.stable at4.loaded 4 at4.pc .x11 (c.input + 16) (by decide) rfl
    intro m same
    change (execute_ITYPE 16 (.Regidx 11) (.Regidx 11) .ADDI).run m = _
    apply execute_addi m _ (.Regidx 11) (.Regidx 11) 16 c.input
    · exact read11 m _ (read_prepared same (by decide) input4)
    · rfl
  have at5 : AtSite c p s t5 5 := at4.register _ _ rfl rfl
  have sp5 : t5.regs.get? .x2 = some (c.stackWord 32) := (unchanged _ (by decide) (by decide) (by decide)).trans sp4
  have node5 : t5.regs.get? .x10 = some c.node := (unchanged _ (by decide) (by decide) (by decide)).trans node4
  have input5 : t5.regs.get? .x11 = some (c.input + 16) := updated _ (by decide)
  let t6 := advanceRegister c.base 5 t5 .x12 (c.stackWord 48)
  have step5 : ClosedStep c p s 5 t5 t6 := by
    apply ClosedStep.writeRegister e at5.stable at5.loaded 5 at5.pc .x12 (c.stackWord 48) (by decide) rfl
    intro m same
    change (execute_ITYPE 16 (.Regidx 2) (.Regidx 12) .ADDI).run m = _
    rw [← stackDelta 32 16]
    apply execute_addi m _ (.Regidx 2) (.Regidx 12) 16 (c.stackWord 32)
    · exact read2 m _ (read_prepared same (by decide) sp5)
    · rfl
  have at6 : AtSite c p s t6 6 := at5.register _ _ rfl rfl
  have jump := callEdge e at6
  let t7 := enterLookup c.base t6
  refine ⟨t7, ?_, ?_, at6.loaded.memory rfl, read_put _ _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact register_chain step0 (register_chain step1 (register_chain step2 (register_chain step3
      (register_chain step4 (register_chain step5 (register_chain jump (.done _)))))))
  · have prior := at6.stable.put .nextPC (sequential c.base 6) rfl
    exact (((prior.put .nextPC (conn c.base) rfl).put .x1 (sequential c.base 6) rfl).put .PC (conn c.base) rfl)
  · rw [show t7.regs.get? .x10 = t6.regs.get? .x10 from enterLookup_reg (by decide) (by decide) (by decide)]
    exact (unchanged _ (by decide) (by decide) (by decide)).trans node5
  · rw [show t7.regs.get? .x11 = t6.regs.get? .x11 from enterLookup_reg (by decide) (by decide) (by decide)]
    exact (unchanged _ (by decide) (by decide) (by decide)).trans input5
  · rw [show t7.regs.get? .x12 = t6.regs.get? .x12 from enterLookup_reg (by decide) (by decide) (by decide)]
    exact updated _ (by decide)
  · rw [show t7.regs.get? .x2 = t6.regs.get? .x2 from enterLookup_reg (by decide) (by decide) (by decide)]
    rw [show c.lookup.stack = c.stackWord 32 from frame_address c]
    exact (unchanged _ (by decide) (by decide) (by decide)).trans sp5
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · change t4.mem = _
    rw [stored_mem]
    apply patchWord_mem_congr
    rw [stored_mem]
    apply patchWord_mem_congr
    exact stored_mem _ _

end Libp2p.OnSent.RISCV64
