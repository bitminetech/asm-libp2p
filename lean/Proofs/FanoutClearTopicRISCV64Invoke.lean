import Proofs.FanoutClearTopicRISCV64Loop

noncomputable section
namespace Libp2p.FanoutClearTopic.RISCV64

open VarintLength.RISCV64 (applyPeerWrites)
open QEvent.RISCV64 (applyPeerWrites_regs put_peers)

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation)
open VarintLength.RISCV64 (aligned_offset patchWord)

set_option maxRecDepth 15000
set_option maxHeartbeats 2200000

theorem slotAligned {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s) (i : Fin 8) :
    (c.slot i.val).toNat % 8 = 0 := by
  have fit := e.stackFits
  have aligned := e.stackAligned
  have bound := i.isLt
  have f : c.frameBase.toNat = c.stack.toNat - 64 :=
    BitVec.toNat_sub_of_le (show 64#64 ≤ c.stack from fit)
  have extent := c.stack.isLt
  have localFit : 8 * i.val < 2^64 := by omega
  have totalFit : c.stack.toNat - 64 + 8 * (Fin.val i) < (2^64 : Nat) := by omega
  unfold Call.slot address
  rw [BitVec.toNat_add, f, BitVec.toNat_ofNat, Nat.mod_eq_of_lt localFit, Nat.mod_eq_of_lt totalFit]
  omega

private theorem callSpill {c : Call} {p : Mapping} {s t : Machine} (e : Entry c p s)
    (stable : Stable p s t) (loaded : Loaded c p t) (which : Bool) (n : Nat)
    (pc : t.regs.get? .PC = some (sitePC c.base (if which then 14 else 13)))
    (stack : t.regs.get? .x2 = some c.frameBase)
    (index : t.regs.get? .x19 = some (BitVec.ofNat 64 n))
    (topic : t.regs.get? .x20 = some (BitVec.ofNat 64 c.request.topic)) :
    let i : Fin 39 := if which then 14 else 13
    let slot : Nat := if which then 6 else 5
    let value := BitVec.ofNat 64 (if which then c.request.topic else n)
    let stage := storeAdvanced p c.base i t (c.slot slot) value
    ClosedStep c p t stage (wrapperEvent c n i) ∧ Stable p s stage ∧ Loaded c p stage ∧
      stage.regs.get? .PC = some (sitePC c.base (if which then 15 else 14)) := by
  have readSP (i : Fin 39) : (rX_bits (.Regidx 2)).run (prepare c.base i t) =
      .ok c.frameBase (prepare c.base i t) :=
    ConnHandle.RISCV64.read_x2 _ _ ((prepareRead (by decide)).trans stack)
  cases which
  · simp only [Bool.false_eq_true, if_false] at pc ⊢
    have known := readX19 (prepare c.base 13 t) _ ((prepareRead (by decide)).trans index)
    obtain ⟨run, st, image⟩ := e.closedStore stable loaded 13 pc (.Regidx 19) (.Regidx 2) 40
      (BitVec.ofNat 64 n) c.frameBase (c.slot 5) rfl known (readSP 13) rfl
      (Or.inl ⟨5, rfl⟩) (slotAligned e 5)
    have obs : observed c.base (siteAt 13) t = wrapperEvent c n 13 := by
      change (⟨_, _, (t.regs.get? .x2).map (fun sp => _)⟩ : Observation) = _
      rw [stack]
      rfl
    refine ⟨obs ▸ run, st, image, ?_⟩
    have pcNext : sequential c.base 13 = sitePC c.base 14 := by
      change c.base + 34#64 + 2#64 = c.base + 36#64
      rw [BitVec.add_assoc]
      rfl
    rw [← pcNext]
    exact read_put _ _ _
  · simp only [if_true] at pc ⊢
    have known := readX20 (prepare c.base 14 t) _ ((prepareRead (by decide)).trans topic)
    obtain ⟨run, st, image⟩ := e.closedStore stable loaded 14 pc (.Regidx 20) (.Regidx 2) 48
      (BitVec.ofNat 64 c.request.topic) c.frameBase (c.slot 6) rfl known (readSP 14) rfl
      (Or.inl ⟨6, rfl⟩) (slotAligned e 6)
    have obs : observed c.base (siteAt 14) t = wrapperEvent c n 14 := by
      change (⟨_, _, (t.regs.get? .x2).map (fun sp => _)⟩ : Observation) = _
      rw [stack]
      rfl
    refine ⟨obs ▸ run, st, image, ?_⟩
    have pcNext : sequential c.base 14 = sitePC c.base 15 := by
      change c.base + 36#64 + 2#64 = c.base + 38#64
      rw [BitVec.add_assoc]
      rfl
    rw [← pcNext]
    exact read_put _ _ _

def callJump (c : Call) (s : Machine) : Machine :=
  put (put (put (prepare c.base 18 s) .nextPC (leaf c.base)) .x1 (resume c.base)) .PC (leaf c.base)

theorem peerPut (s : Machine) (r : Register) (v : RegisterType r) (ws : List Peer) :
    put (applyPeerWrites s ws) r v = applyPeerWrites (put s r v) ws :=
  put_peers s r v ws

theorem jumpToLeaf {c : Call} {p : Mapping} {s t : Machine} (e : Entry c p s) (n : Nat)
    (stable : Stable p s t) (loaded : Loaded c p t)
    (pc : t.regs.get? .PC = some (sitePC c.base 18)) :
    ClosedStep c p t (callJump c t) (wrapperEvent c n 18) ∧ Stable p s (callJump c t) ∧
      Loaded c p (callJump c t) := by
  let m := prepare c.base 18 t
  have ret : sequential c.base 18 = resume c.base := by
    change c.base + 44#64 + 4#64 = c.base + 48#64
    rw [BitVec.add_assoc]
    rfl
  have preStable : Stable p s m := stable.put .nextPC _ rfl
  have link : m.regs.get? .nextPC = some (resume c.base) :=
    (read_put t .nextPC (sequential c.base 18)).trans (congrArg some ret)
  have effect : ∀ writes : List Peer, (∀ w ∈ writes, PeerSafe c p w.1) →
      (QEvent.RISCV64.executeScalar (siteAt 18).scalar).run (applyPeerWrites m writes) =
      .ok (.Retire_Success ()) (applyPeerWrites ((put (put m .nextPC (leaf c.base)) .x1 (resume c.base))) writes) := by
    intro writes safe
    have profW := e.profile _ (preStable.trans (Stable.peers m writes (fun w hw => (safe w hw).1)))
    change (execute_JAL (-13740#21) (.Regidx 1)).run (applyPeerWrites m writes) = _
    have target : sitePC c.base 18 + (-13740#21).signExtend 64 = leaf c.base := call_target _
    have aligned : Sail.BitVec.access (sitePC c.base 18 + (-13740#21).signExtend 64) 0 = 0#1 :=
      target.symm ▸ e.leafTarget
    have run := MplexHeader.RISCV64.execute_call (applyPeerWrites m writes) _ (resume c.base) (-13740#21)
      (by rw [applyPeerWrites_regs]; exact (prepareRead (by decide)).trans pc)
      (by rw [applyPeerWrites_regs,link]) aligned
      profW.compressed
    rwa [target,peerPut,peerPut] at run
  have next : (put (put m .nextPC (leaf c.base)) .x1 (resume c.base)).regs.get? .nextPC =
      some (leaf c.base) := by
    rw [read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x1)]
    exact read_put _ _ _
  exact ⟨e.closedRetire stable loaded 18 pc effect _ next,
    ((preStable.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl, loaded.memory rfl⟩

theorem callJumpOther (c : Call) (s : Machine) (r : Register)
    (a : r ≠ .PC) (b : r ≠ .x1) (d : r ≠ .nextPC) :
    (callJump c s).regs.get? r = s.regs.get? r := by
  unfold callJump
  rw [read_put_other _ _ _ _ a, read_put_other _ _ _ _ b, read_put_other _ _ _ _ d, prepareRead d]

structure CallStage (c : Call) (p : Mapping) (s t u : Machine) (n : Nat) : Prop where
  run : ClosedRun c p ([13,14,15,16,17,18].map (wrapperEvent c n)) t u
  stable : Stable p s u
  loaded : Loaded c p u
  pc : u.regs.get? .PC = some (leaf c.base)
  link : u.regs.get? .x1 = some (resume c.base)
  nodeArg : u.regs.get? .x10 = some c.request.state
  indexArg : u.regs.get? .x11 = some (c.slot 5)
  offsetArg : u.regs.get? .x12 = some (c.slot 7)
  memory : u.mem = (patchWord (patchWord t (p.physical (c.slot 5)) (BitVec.ofNat 64 n))
    (p.physical (c.slot 6)) (BitVec.ofNat 64 c.request.topic)).mem
  registers : ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x1 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 →
    u.regs.get? r = t.regs.get? r

theorem setupCall {c : Call} {p : Mapping} {s t : Machine} (e : Entry c p s) (n : Nat)
    (stable : Stable p s t) (loaded : Loaded c p t)
    (pc : t.regs.get? .PC = some (sitePC c.base 13))
    (stack : t.regs.get? .x2 = some c.frameBase) (state : t.regs.get? .x9 = some c.request.state)
    (index : t.regs.get? .x19 = some (BitVec.ofNat 64 n))
    (topic : t.regs.get? .x20 = some (BitVec.ofNat 64 c.request.topic)) :
    ∃ u, CallStage c p s t u n := by
  let a := storeAdvanced p c.base 13 t (c.slot 5) (BitVec.ofNat 64 n)
  let b := storeAdvanced p c.base 14 a (c.slot 6) (BitVec.ofNat 64 c.request.topic)
  let d := advanceRegister c.base 15 b .x10 c.request.state
  let f := advanceRegister c.base 16 d .x11 (c.slot 5)
  let g := advanceRegister c.base 17 f .x12 (c.slot 7)
  let u := callJump c g
  obtain ⟨r13,s13,l13,p14⟩ := callSpill e stable loaded false n pc stack index topic
  have stackA : a.regs.get? .x2 = some c.frameBase :=
    (storeOther _ _ _ _ _ _ (by decide) (by decide)).trans stack
  have indexA : a.regs.get? .x19 = some (BitVec.ofNat 64 n) :=
    (storeOther _ _ _ _ _ _ (by decide) (by decide)).trans index
  have topicA : a.regs.get? .x20 = some (BitVec.ofNat 64 c.request.topic) :=
    (storeOther _ _ _ _ _ _ (by decide) (by decide)).trans topic
  obtain ⟨r14,s14,l14,p15⟩ := callSpill e s13 l13 true n p14 stackA indexA topicA
  have unchanged (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) :
      b.regs.get? r = t.regs.get? r :=
    (storeOther _ _ _ _ _ _ pc next).trans (storeOther _ _ _ _ _ _ pc next)
  have bState := (unchanged .x9 (by decide) (by decide)).trans state
  have bStack := (unchanged .x2 (by decide) (by decide)).trans stack
  have dStack : d.regs.get? .x2 = some c.frameBase :=
    (advanceRegOther _ _ _ _ _ (by decide) (by decide) (by decide)).trans bStack
  have fStack : f.regs.get? .x2 = some c.frameBase :=
    (advanceRegOther _ _ _ _ _ (by decide) (by decide) (by decide)).trans dStack
  have move : (QEvent.RISCV64.executeScalar (siteAt 15).scalar).run (prepare c.base 15 b) =
      .ok (.Retire_Success ()) (put (prepare c.base 15 b) .x10 c.request.state) := by
    have args := readX9 (prepare c.base 15 b) c.request.state ((prepareRead (by decide)).trans bState)
    have writer : (wX_bits (.Regidx 10) (0#64 + c.request.state)).run (prepare c.base 15 b) =
        .ok () (put (prepare c.base 15 b) .x10 (0#64 + c.request.state)) := rfl
    have run := ShellSize.RISCV64.execute_add _ (.Regidx 0) (.Regidx 9) (.Regidx 10)
      0 c.request.state _ rfl args writer
    rw [BitVec.zero_add] at run
    exact run
  have r15 : ClosedStep c p b d (wrapperEvent c n 15) :=
    e.closedWriteRegister s14 l14 15 p15 .x10 _ (by decide) move
  have s15 := advance_stable s14 c.base 15 .x10 c.request.state rfl
  have l15 : Loaded c p d := l14.memory rfl
  have p16 := advancePc c.base 15 16 b .x10 c.request.state rfl
  have arg1 : (QEvent.RISCV64.executeScalar (siteAt 16).scalar).run (prepare c.base 16 d) =
      .ok (.Retire_Success ()) (put (prepare c.base 16 d) .x11 (c.slot 5)) := by
    have sp := ConnHandle.RISCV64.read_x2 (prepare c.base 16 d) c.frameBase
      ((prepareRead (by decide)).trans dStack)
    exact ShellSize.RISCV64.execute_addi _ _ (.Regidx 2) (.Regidx 11) 40 c.frameBase sp rfl
  have r16 : ClosedStep c p d f (wrapperEvent c n 16) :=
    e.closedWriteRegister s15 l15 16 p16 .x11 _ (by decide) arg1
  have s16 := advance_stable s15 c.base 16 .x11 (c.slot 5) rfl
  have l16 : Loaded c p f := l15.memory rfl
  have p17 := advancePc c.base 16 17 d .x11 (c.slot 5) rfl
  have arg2 : (QEvent.RISCV64.executeScalar (siteAt 17).scalar).run (prepare c.base 17 f) =
      .ok (.Retire_Success ()) (put (prepare c.base 17 f) .x12 (c.slot 7)) := by
    have sp := ConnHandle.RISCV64.read_x2 (prepare c.base 17 f) c.frameBase
      ((prepareRead (by decide)).trans fStack)
    exact ShellSize.RISCV64.execute_addi _ _ (.Regidx 2) (.Regidx 12) 56 c.frameBase sp rfl
  have r17 : ClosedStep c p f g (wrapperEvent c n 17) :=
    e.closedWriteRegister s16 l16 17 p17 .x12 _ (by decide) arg2
  have s17 := advance_stable s16 c.base 17 .x12 (c.slot 7) rfl
  have l17 : Loaded c p g := l16.memory rfl
  have p18 := advancePc c.base 17 18 f .x12 (c.slot 7) rfl
  obtain ⟨r18,s18,l18⟩ := jumpToLeaf e n s17 l17 p18
  refine ⟨u, ⟨.next r13 (.next r14 (.next r15 (.next r16 (.next r17 (.next r18 (.done _)))))),
    s18,l18,read_put _ _ _, ?_, ?_, ?_, ?_, rfl, ?_⟩⟩
  · unfold u callJump
    rw [read_put_other _ _ _ _ (by decide : Register.x1 ≠ .PC)]
    exact read_put _ _ _
  · rw [callJumpOther _ _ _ (by decide) (by decide) (by decide)]
    exact (advanceRegOther _ _ _ _ _ (by decide) (by decide) (by decide)).trans
      ((advanceRegOther _ _ _ _ _ (by decide) (by decide) (by decide)).trans
        (advanceKnown _ _ _ .x10 _ (by decide)))
  · rw [callJumpOther _ _ _ (by decide) (by decide) (by decide)]
    exact (advanceRegOther _ _ _ _ _ (by decide) (by decide) (by decide)).trans
      (advanceKnown _ _ _ .x11 _ (by decide))
  · rw [callJumpOther _ _ _ (by decide) (by decide) (by decide)]
    exact advanceKnown _ _ _ .x12 _ (by decide)
  · intro r noPC noNext noLink noState noIndex noOut
    rw [callJumpOther _ _ _ noPC noLink noNext]
    exact (advanceRegOther _ _ _ _ _ noPC noNext noOut).trans
      ((advanceRegOther _ _ _ _ _ noPC noNext noIndex).trans
        ((advanceRegOther _ _ _ _ _ noPC noNext noState).trans (unchanged r noPC noNext)))

end Libp2p.FanoutClearTopic.RISCV64
