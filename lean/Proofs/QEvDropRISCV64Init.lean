import Proofs.QEvDropRISCV64Setup

noncomputable section

namespace Libp2p.QEvDrop.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open QEvent.RISCV64 (Observation applyPeerWrites_regs put_peers)
open VarintLength.RISCV64 (region_contains_offset patchWord applyPeerWrites)
open MplexHeader.RISCV64 (physicalApart)

set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Placement} {s t u : Machine} {i j : Fin 33}

theorem sameView (p : Placement) (eq : t.mem = s.mem) : p.view t = p.view s := by
  simp only [Placement.view, eq]

def SavedLink (c : Call) (p : Placement) (s t : Machine) : Prop :=
  t.mem = (patchWord s (p.physical (c.slot 72)) c.returnPC).mem

theorem SavedLink.state (e : Entry c p s) (h : SavedLink c p s t) {a : Address}
    (span : Span c.state a 8) : mappedBytes (p.view t) a 8 = mappedBytes (p.view s) a 8 := by
  rw [sameView p h]
  exact e.unchanged (.inr (.inl rfl)) _ (fun x hx y hy => Ne.symm
    (e.frameState _ (slotSpan e.frameValid 72 (n := 8) (by decide) y hy) _ (span x hx)))

theorem inputSpan (e : Entry c p s) : Span c.arg c.input 8 :=
  fun i hi => region_contains_offset c.arg e.inputValid i hi

theorem SavedLink.input (e : Entry c p s) (h : SavedLink c p s t) :
    mappedBytes (p.view t) c.input 8 = BitVec.ofNat 64 c.accepted := by
  rw [sameView p h, ← e.acceptedWord]
  exact e.unchanged (.inr (.inl rfl)) _ (fun x hx y hy => Ne.symm
    (e.frameInput _ (slotSpan e.frameValid 72 (n := 8) (by decide) y hy) _ (inputSpan e x hx)))

structure LoopAt (c : Call) (p : Placement) (s t : Machine) (k : Fin 33)
    (cursor n : Nat) : Prop where
  site : AtSite c p s t k
  stack : t.regs.get? .x2 = some c.frameBase
  queue : t.regs.get? .x10 = some c.events
  left : t.regs.get? .x11 = some (BitVec.ofNat 64 n)
  position : t.regs.get? .x13 = some (BitVec.ofNat 64 cursor)
  limit : t.regs.get? .x14 = some (BitVec.ofNat 64 (byteCount c.records))
  part : t.regs.get? .x15 = some (c.queue partOffset)
  mem : SavedLink c p s t

theorem setup (e : Entry c p s) :
    ∃ t, ClosedRun c p s ((setupTrace c).map Sum.inl) t ∧ LoopAt c p s t 6 0 c.accepted := by
  obtain ⟨a, at2, sp, arg, state, mem, first⟩ := ready_storeLink e
  have saved : SavedLink c p s a := mem
  let b := advanceRegister c.base 2 a .x11 (BitVec.ofNat 64 c.accepted)
  have step2 : ClosedStep c p 2 (wrapperEvent c 2 (some (false,c.input,8))) a b := by
    refine ClosedStep.load e at2.stable at2.loaded 2 at2.pc .x11 _ id (by decide)
      (.Regidx 11) (.Regidx 11) 0 rfl c.input _ (BitVec.add_zero _) (.inl rfl)
      e.inputAligned (saved.input e) ⟨c.arg, by simp [Call.regions], inputSpan e⟩
      (fun m eq => read11 m _ (read_prepared eq (by decide) arg)) (fun _ => rfl) ?_
    change wrapperEvent c 2 ((a.regs.get? .x11).map fun v => (false,v,8)) = _
    rw [arg]; rfl
  have at3 : AtSite c p s b 3 := at2.register _ _ rfl rfl
  have arg3 : b.regs.get? .x10 = some c.events :=
    (unchanged _ (by decide) (by decide) (by decide)).trans state
  let d := advanceRegister c.base 3 b .x14 (BitVec.ofNat 64 (byteCount c.records))
  have step3 : ClosedStep c p 3 (wrapperEvent c 3 (some (false,c.queue 16,8))) b d := by
    have span := stateSpan e.stateValid 16 (n := 8) (by decide)
    have word : mappedBytes (p.view b) (c.queue 16) 8 = BitVec.ofNat 64 (byteCount c.records) :=
      (saved.state e span).trans e.countWord
    refine ClosedStep.load e at3.stable at3.loaded 3 at3.pc .x14 _ id (by decide)
      (.Regidx 10) (.Regidx 14) 16 rfl c.events _ rfl (.inr (.inl rfl))
      (aligned_offset _ 16 e.stateAligned (by decide)) word ⟨c.state, by simp [Call.regions], span⟩
      (fun m eq => read10 m _ (read_prepared eq (by decide) arg3)) (fun _ => rfl) ?_
    change wrapperEvent c 3 ((b.regs.get? .x10).map fun v => (false,v+16,8)) = _
    rw [arg3]; rfl
  have at4 : AtSite c p s d 4 := at3.register _ _ rfl rfl
  have arg4 : d.regs.get? .x10 = some c.events :=
    (unchanged _ (by decide) (by decide) (by decide)).trans arg3
  let f := advanceRegister c.base 4 d .x15 (c.queue partOffset)
  have step4 : ClosedStep c p 4 (wrapperEvent c 4) d f := by
    refine ClosedStep.writeRegister e at4.stable at4.loaded 4 at4.pc .x15 _ (by decide) rfl ?_
    intro m eq
    exact ShellSize.RISCV64.execute_addi m _ (.Regidx 10) (.Regidx 15) 24 c.events
      (read10 m _ (read_prepared eq (by decide) arg4)) rfl
  have at5 : AtSite c p s f 5 := at4.register _ _ rfl rfl
  let v := advanceRegister c.base 5 f .x13 0#64
  have step5 : ClosedStep c p 5 (wrapperEvent c 5) f v := by
    refine ClosedStep.writeRegister e at5.stable at5.loaded 5 at5.pc .x13 _ (by decide) rfl ?_
    intro m _
    exact ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 13) 0 0#64 rfl rfl
  refine ⟨v, first.append (register_chain step2 (register_chain step3 (register_chain step4
    (register_chain step5 (.done _))))), at5.register _ _ rfl rfl, ?_, ?_, ?_, updated _ (by decide),
    ?_, ?_, saved⟩
  · simpa (disch := decide) only [v,f,d,b,advanceRegister,prepare,read_put_other] using sp
  · simpa (disch := decide) only [v,f,advanceRegister,prepare,read_put_other] using arg4
  · simp (disch := decide) only [v,f,d,b,advanceRegister,prepare,read_put_other,read_put]
  · simp (disch := decide) only [v,f,d,advanceRegister,prepare,read_put_other,read_put]
  · simp (disch := decide) only [v,f,advanceRegister,prepare,read_put_other,read_put]

end Libp2p.QEvDrop.RISCV64
