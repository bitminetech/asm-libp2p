import Proofs.SendsPartialRISCV64Memory

namespace Libp2p.SendsPartial.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation applyPeerWrites_regs put_peers)
open VarintLength.RISCV64 (applyPeerWrites patchWord)
open ShellSize.RISCV64 (execute_addi)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000

def enterTopic (base : Address) (s : Machine) : Machine :=
  put (put (put (prepare base 11 s) .nextPC (topicEntry base)) .x1
    (topicResume base)) .PC (topicEntry base)

private theorem topic_call_edge {c : Call} {p : Placement} {s t : Machine} (e : Entry c p s)
    (scene : AtSite c p s t 11) :
    ClosedStep c p 11 t (enterTopic c.base t) := by
  refine ⟨rfl, ?_⟩
  intro writes safe
  let u := applyPeerWrites t writes
  let m := prepare c.base 11 u
  have stable := scene.stable.trans (Stable.peers t writes (fun w member => (safe w member).1))
  have loaded := scene.loaded.peers e writes safe
  have pc : u.regs.get? .PC = some (sitePC c.base 11) := by
    simpa only [u, applyPeerWrites_regs] using scene.pc
  have atPC : m.regs.get? .PC = some (sitePC c.base 11) := (prepare_read (by decide)).trans pc
  have profile := e.profile m (stable.put .nextPC (sequential c.base 11) rfl)
  have target : sitePC c.base 11 + (-16440#21).signExtend 64 = topicEntry c.base := by
    unfold sitePC topicEntry
    rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  have aligned : Sail.BitVec.access (topicEntry c.base) 0 = 0#1 :=
    halfword_aligned_of_toNat (topicEntry c.base) e.topicEven
  have jump := MplexHeader.RISCV64.execute_call m (sitePC c.base 11) (sequential c.base 11)
    (-16440#21) atPC (read_put _ _ _) (target.symm ▸ aligned) profile.1
  have resume : sequential c.base 11 = topicResume c.base := by
    unfold sequential sitePC topicResume
    rw [BitVec.add_assoc]
    rfl
  rw [target, resume] at jump
  have effect : (QEvent.RISCV64.executeScalar (siteAt 11).scalar).run m =
      .ok (.Retire_Success ()) (put (put m .nextPC (topicEntry c.base)) .x1 (topicResume c.base)) := jump
  have atNext : (put (put m .nextPC (topicEntry c.base)) .x1 (topicResume c.base)).regs.get? .nextPC =
      some (topicEntry c.base) := (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have ran := (e.ready stable loaded 11 pc).retire effect _ atNext
  simpa only [u, m, enterTopic, prepare, put_peers] using ran

structure TopicReady (c : Call) (p : Placement) (s t u : Machine) : Prop where
  ran : ClosedRun c p t (([7,8,9,10,11] : List (Fin 27)).map (wrapperEvent c)) u
  stable : Stable p s u
  loaded : Loaded c p u
  pc : u.regs.get? .PC = some (topicEntry c.base)
  state : u.regs.get? .x10 = some c.state
  query : u.regs.get? .x11 = some c.index
  output : u.regs.get? .x12 = some (c.slot 5)
  sp : u.regs.get? .x2 = some c.frameBase
  link : u.regs.get? .x1 = some (topicResume c.base)
  memory : u.mem = (flagsMem c p s).mem

theorem bridge_run {c : Call} {p : Placement} {s t u : Machine} (e : Entry c p s)
    (f : FlagsReturned c p s t u) : ∃ v, TopicReady c p s u v := by
  have scene7 : AtSite c p s u 7 := ⟨f.stable, f.loaded, f.pc⟩
  have aligned := frame_aligned e.stackAligned e.stackFits
  let a8 := advanceRegister c.base 7 u .x10 c.state
  have step7 : ClosedStep c p 7 u a8 := by
    apply ClosedStep.load e scene7.stable scene7.loaded 7 scene7.pc .x10 c.state id (by decide)
      (.Regidx 2) (.Regidx 10) 8 rfl c.frameBase (c.slot 1) rfl (slot_read c 1)
      (stack_slot c 1 aligned) ((word_mem f.memory).trans (flagsStateWord e)) (slot_loan e 1)
    · intro m same
      exact read2 m _ (read_prepared (base := c.base) (i := 7) (s := u) same (by decide) f.sp)
    · intro m; rfl
    · change Observation.mk _ _ ((u.regs.get? .x2).map fun a => (false,a + 8#64,8)) = _
      rw [f.sp]
      rfl
  have scene8 : AtSite c p s a8 8 := scene7.register .x10 c.state rfl rfl
  have sp8 : a8.regs.get? .x2 = some c.frameBase :=
    (unchanged (i := 7) (r := .x10) c.state (by decide) (by decide) (by decide)).trans f.sp
  have state8 : a8.regs.get? .x10 = some c.state := updated _ (by decide)
  let a9 := advanceRegister c.base 8 a8 .x11 c.query
  have step8 : ClosedStep c p 8 a8 a9 := by
    apply ClosedStep.load e scene8.stable scene8.loaded 8 scene8.pc .x11 c.query id (by decide)
      (.Regidx 2) (.Regidx 11) 16 rfl c.frameBase (c.slot 2) rfl (slot_read c 2)
      (stack_slot c 2 aligned) ((word_mem f.memory).trans (flagsQueryWord e)) (slot_loan e 2)
    · intro m same
      exact read2 m _ (read_prepared (base := c.base) (i := 8) (s := a8) same (by decide) sp8)
    · intro m; rfl
    · change Observation.mk _ _ ((a8.regs.get? .x2).map fun a => (false,a + 16#64,8)) = _
      rw [sp8]
      rfl
  have scene9 : AtSite c p s a9 9 := scene8.register .x11 c.query rfl rfl
  have qry9 : a9.regs.get? .x11 = some c.query := updated _ (by decide)
  let a10 := advanceRegister c.base 9 a9 .x11 c.index
  have step9 : ClosedStep c p 9 a9 a10 := by
    apply ClosedStep.writeRegister e scene9.stable scene9.loaded 9 scene9.pc .x11 c.index (by decide) rfl
    intro m same
    change (execute_ITYPE 8 (.Regidx 11) (.Regidx 11) .ADDI).run m = _
    exact execute_addi m _ (.Regidx 11) (.Regidx 11) 8 c.query
      (read11 m _ (read_prepared (base := c.base) (i := 9) (s := a9) same (by decide) qry9)) rfl
  have scene10 : AtSite c p s a10 10 := scene9.register .x11 c.index rfl rfl
  have sp10 : a10.regs.get? .x2 = some c.frameBase :=
    (unchanged (i := 9) (r := .x11) c.index (by decide) (by decide) (by decide)).trans
      ((unchanged (i := 8) (r := .x11) c.query (by decide) (by decide) (by decide)).trans sp8)
  let a11 := advanceRegister c.base 10 a10 .x12 (c.slot 5)
  have step10 : ClosedStep c p 10 a10 a11 := by
    apply ClosedStep.writeRegister e scene10.stable scene10.loaded 10 scene10.pc .x12 (c.slot 5) (by decide) rfl
    intro m same
    change (execute_ITYPE 40 (.Regidx 2) (.Regidx 12) .ADDI).run m = _
    exact execute_addi m _ (.Regidx 2) (.Regidx 12) 40 c.frameBase
      (read2 m _ (read_prepared (base := c.base) (i := 10) (s := a10) same (by decide) sp10)) rfl
  have scene11 : AtSite c p s a11 11 := scene10.register .x12 (c.slot 5) rfl rfl
  let v := enterTopic c.base a11
  have step11 := topic_call_edge e scene11
  have still : Stable p s v := (((scene11.stable.put .nextPC _ rfl).put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl
  have keep (r : Register) (hpc : r ≠ .PC) (hlink : r ≠ .x1) (hnext : r ≠ .nextPC) :
      v.regs.get? r = a11.regs.get? r :=
    (read_put_other _ _ _ _ hpc).trans ((read_put_other _ _ _ _ hlink).trans
      ((read_put_other _ _ _ _ hnext).trans (prepare_read hnext)))
  refine ⟨v, ?_, still, scene11.loaded.memory rfl, read_put _ _ _, ?_, ?_, ?_, ?_, ?_, f.memory⟩
  · exact register_chain step7 (register_chain step8 (register_chain step9
      (register_chain step10 (register_chain step11 (.done v)))))
  · exact (keep .x10 (by decide) (by decide) (by decide)).trans
      ((unchanged (i := 10) (r := .x12) _ (by decide) (by decide) (by decide)).trans
      ((unchanged (i := 9) (r := .x11) _ (by decide) (by decide) (by decide)).trans
      ((unchanged (i := 8) (r := .x11) _ (by decide) (by decide) (by decide)).trans state8)))
  · exact (keep .x11 (by decide) (by decide) (by decide)).trans
      ((unchanged (i := 10) (r := .x12) _ (by decide) (by decide) (by decide)).trans (updated _ (by decide)))
  · exact (keep .x12 (by decide) (by decide) (by decide)).trans (updated _ (by decide))
  · exact (keep .x2 (by decide) (by decide) (by decide)).trans
      ((unchanged (i := 10) (r := .x12) _ (by decide) (by decide) (by decide)).trans sp10)
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

end Libp2p.SendsPartial.RISCV64
