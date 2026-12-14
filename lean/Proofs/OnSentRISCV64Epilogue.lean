import Requirements.OnSentRISCV64Equal
import Proofs.OnSentRISCV64Clamp

noncomputable section

namespace Libp2p.OnSent.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine Observation)
open MplexHeader.RISCV64 (Outside physicalApart mapped_saved_word mapped_outside_word)
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset applyPeerWrites)

set_option maxRecDepth 200000
set_option maxHeartbeats 1300000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine} {i j : Fin 24}

open QEvent.RISCV64 (applyPeerWrites_regs put_peers)

structure Ready (c : Call) (p : Mapping) (s t : Machine) : Prop where
  site : AtSite c p s t 21
  stack : t.regs.get? .x2 = some (c.stackWord 32)
  link : mappedBytes (p.view t) (c.stackWord 56) 8 = c.returnPC
  value : t.regs.get? .x10 = some (status (c.change p s))
  written : Written c p s t
  word : ResultWord c p s t

structure Returned (c : Call) (p : Mapping) (s t : Machine) : Prop where
  stable : Stable p s t
  pc : t.regs.get? .PC = some c.returnPC
  link : t.regs.get? .x1 = some c.returnPC
  stack : t.regs.get? .x2 = some c.stack
  value : t.regs.get? .x10 = some (status (c.change p s))
  written : Written c p s t
  word : ResultWord c p s t

theorem epilogue (e : Entry c p s) (r : Ready c p s t) :
    ∃ v, ClosedRun c p (path c p s [21,22,23]) t v ∧ Returned c p s v := by
  let a := advanceRegister c.base 21 t .x1 c.returnPC
  let d := advanceRegister c.base 22 a .x2 c.stack
  let v := put (put (prepare c.base 23 d) .nextPC c.returnPC) .PC c.returnPC
  have one : ClosedStep c p s 21 t a := by
    refine ClosedStep.load e r.site.stable r.site.loaded 21 r.site.pc .x1 _ id (by decide)
      (.Regidx 2) (.Regidx 1) 24 rfl _ _ (stackPlus c 32 24) (slot_read c 7) (slotAlign e _ (by decide))
      r.link (slot_loan e 7) (fun m eq => read2 m _ (read_prepared eq (by decide) r.stack))
      (fun _ => rfl) ?_
    simp only [observed, expected, r.stack, Option.map_some]
    exact congrArg (fun x => Observation.mk _ _ (some (x, (8 : Nat)))) (stackPlus c 32 24)
  have here : AtSite c p s a 22 := r.site.register _ _ rfl rfl
  have sp : a.regs.get? .x2 = some (c.stackWord 32) :=
    (unchanged _ (by decide) (by decide) (by decide)).trans r.stack
  have two : ClosedStep c p s 22 a d := by
    refine ClosedStep.writeRegister e here.stable here.loaded 22 here.pc .x2 _ (by decide) rfl ?_
    intro m eq
    change (execute_ITYPE 32#12 (.Regidx 2) (.Regidx 2) .ADDI).run m = _
    refine ShellSize.RISCV64.execute_addi m _ _ _ _ _ (read2 m _ (read_prepared eq (by decide) sp)) ?_
    have restore : c.stackWord 32 + sign_extend (m := 64) 32#12 = c.stack := by
      rw [← frame_address]
      exact BitVec.sub_add_cancel _ _
    rw [restore]
    rfl
  have last : AtSite c p s d 23 := here.register _ _ rfl rfl
  have ra : a.regs.get? .x1 = some c.returnPC := updated _ (by decide)
  have link : d.regs.get? .x1 = some c.returnPC :=
    (unchanged _ (by decide) (by decide) (by decide)).trans ra
  have stack : d.regs.get? .x2 = some c.stack := updated _ (by decide)
  have valA : a.regs.get? .x10 = some (status (c.change p s)) :=
    (unchanged _ (by decide) (by decide) (by decide)).trans r.value
  have valD : d.regs.get? .x10 = some (status (c.change p s)) :=
    (unchanged _ (by decide) (by decide) (by decide)).trans valA
  have three : ClosedStep c p s 23 d v := by
    refine ⟨wrapper_live e 23 last.pc, rfl, ?_⟩
    intro writes safe
    obtain ⟨stable, fetch⟩ := peerReady e last writes safe
    have h : (prepare c.base 23 (applyPeerWrites d writes)).regs.get? .x1 = some c.returnPC := by
      rw [prepare_read (by decide), applyPeerWrites_regs, link]
    have profile := e.wrapperProfile _ (stable.put .nextPC (sequential c.base 23) rfl)
    have ran := fetch.retire (MplexHeader.RISCV64.execute_saved_return _ c.returnPC
      (sequential c.base 23) h (read_put _ _ _) e.returnTarget profile.compressed profile.noLandingPads)
      c.returnPC (read_put _ _ _)
    simpa only [v, prepare, put_peers] using ran
  have pc : v.regs.get? .PC = some c.returnPC := read_put _ _ _
  have stable := ((last.stable.put .nextPC (sequential c.base 23) rfl).put .nextPC c.returnPC rfl).put .PC c.returnPC rfl
  refine ⟨v, .next (fun w h => one.edge w h) (.next (fun w h => two.edge w h)
    (.next (fun w h => three.edge w h) (.done _ pc))), stable, pc, ?_, ?_, ?_, ?_, ?_⟩
  · simpa (disch := decide) only [v, prepare, read_put_other] using link
  · simpa (disch := decide) only [v, prepare, read_put_other] using stack
  · simpa (disch := decide) only [v, prepare, read_put_other] using valD
  · obtain ⟨before, outside, mem⟩ := r.written
    exact ⟨before, outside, mem⟩
  · exact r.word

end Libp2p.OnSent.RISCV64
