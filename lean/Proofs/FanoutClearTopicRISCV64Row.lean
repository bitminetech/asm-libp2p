import Proofs.FanoutClearTopicRISCV64Leaf
import Proofs.VarintGetRISCV64Steps

noncomputable section
namespace Libp2p.FanoutClearTopic.RISCV64

open VarintLength.RISCV64 (applyPeerWrites)
open QEvent.RISCV64 (applyPeerWrites_regs put_peers)

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation)
open ConnHandle.RISCV64 (read_x2 read_x5 read_x10)
open VarintGet.RISCV64 (read_x6)
open Decay.RISCV64 (branchTaken)
open VarintLength.RISCV64 (aligned_offset)

set_option maxRecDepth 14000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false

theorem stateAddressAligned {i : Input} (g : i.Geometry) {o : Nat}
    (fit : o + 8 ≤ i.bytes) (aligned : o % 8 = 0) :
    (address i.state o).toNat % 8 = 0 := by
  have space := g.stateSpan
  have state := g.stateAligned
  unfold address
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : o < 2^64),
    Nat.mod_eq_of_lt (by omega : i.state.toNat + o < 2^64)]
  omega

theorem flagsAligned {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s) {n : Nat}
    (valid : n < c.request.peers) : (c.request.flagsAddress n).toNat % 8 = 0 := by
  apply stateAddressAligned e.geometry (flagsFits e.geometry valid)
  have aligned := e.geometry.peerTopicLayout.offsetAligned
  unfold Input.flagsOffset PeerTopicAt.slotOffset PeerTopicAt.recordSize
  rw [Nat.add_mod, aligned]
  simp [Nat.mul_mod]

theorem countAligned {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s) :
    c.request.countAddress.toNat % 8 = 0 := by
  apply stateAddressAligned e.geometry (countFits e.geometry)
  have aligned := e.geometry.topicLayout.offsetAligned
  rw [e.geometry.topicMatches]
  unfold TopicAt.slotOffset TopicAt.topicStride fanoutCountField
  omega

def markedTarget (c : Call) (n : Nat) : Address :=
  sitePC c.base (if member (c.request.flags n) then 24 else 29)

structure Inspected (c : Call) (p : Mapping) (s v t : Machine) (n : Nat) : Prop where
  run : ClosedRun c p ([19,20,21,22,23].map (wrapperEvent c n)) v t
  stable : Stable p s t
  loaded : Loaded c p t
  pc : t.regs.get? .PC = some (markedTarget c n)
  flags : t.regs.get? .x5 = some (c.request.flags n)
  pointer : t.regs.get? .x10 = some (c.request.flagsAddress n)
  memory : t.mem = v.mem
  registers : ∀ r : Register, r ≠ .PC → r ≠ .nextPC → r ≠ .x5 → r ≠ .x6 → r ≠ .x10 →
    t.regs.get? r = v.regs.get? r

theorem inspectRow {c : Call} {p : Mapping} {s u v : Machine} {n : Nat} (e : Entry c p s)
    (back : Returned c p s u v n) (valid : n < c.request.peers)
    (stack : v.regs.get? .x2 = some c.frameBase)
    (state : v.regs.get? .x9 = some c.request.state)
    (flags : mappedBytes (p.view v) (c.request.flagsAddress n) 8 = c.request.flags n) :
    ∃ t, Inspected c p s v t n := by
  let offset := BitVec.ofNat 64 (c.request.flagsOffset n)
  let ptr := c.request.flagsAddress n
  let value := c.request.flags n
  let a := advanceRegister c.base 19 v .x5 offset
  let b := advanceRegister c.base 20 a .x10 ptr
  let d := advanceRegister c.base 21 b .x5 value
  let f := advanceRegister c.base 22 d .x6 (value &&& fanoutMask)
  have block := read_x2 (prepare c.base 19 v) c.frameBase ((prepareRead (by decide)).trans stack)
  have load := e.closedLoad back.stable back.loaded 19 back.pc (.Regidx 2) (.Regidx 5) .x5 id 56
    c.frameBase (c.slot 7) rfl block (Or.inl (Or.inl ⟨7,rfl⟩)) rfl (slotAligned e 7)
    (fun _ => rfl) (by decide) rfl
  change ClosedStep c p v (advanceRegister c.base 19 v .x5 (mappedBytes (p.view v) (c.slot 7) 8))
    (observed c.base (siteAt 19) v) ∧ _ at load
  rw [back.offset] at load
  obtain ⟨r19,s19,l19⟩ := load
  have obs19 : observed c.base (siteAt 19) v = wrapperEvent c n 19 := by
    change (⟨_, _, (v.regs.get? .x2).map (fun sp => _)⟩ : Observation) = _
    rw [stack]
    rfl
  have p20 := advancePc c.base 19 20 v .x5 offset rfl
  have stateA : a.regs.get? .x9 = some c.request.state :=
    (advanceRegOther _ _ _ _ _ (by decide) (by decide) (by decide)).trans state
  have add : (QEvent.RISCV64.executeScalar (siteAt 20).scalar).run (prepare c.base 20 a) =
      .ok (.Retire_Success ()) (put (prepare c.base 20 a) .x10 ptr) := by
    let m := prepare c.base 20 a
    change (execute_RTYPE (.Regidx 5) (.Regidx 9) (.Regidx 10) .ADD).run m = _
    have off := read_x5 m offset ((prepareRead (by decide)).trans (advanceKnown _ _ _ .x5 _ (by decide)))
    have node := readX9 m c.request.state ((prepareRead (by decide)).trans stateA)
    have writer : (wX_bits (.Regidx 10) (c.request.state + offset)).run m =
        .ok () (put m .x10 (c.request.state + offset)) := rfl
    have effect := ShellSize.RISCV64.execute_add m (.Regidx 9) (.Regidx 5) (.Regidx 10)
      c.request.state offset _ node off writer
    exact effect
  have r20 : ClosedStep c p a b (wrapperEvent c n 20) :=
    e.closedWriteRegister s19 l19 20 p20 .x10 ptr (by decide) add
  have s20 := advance_stable s19 c.base 20 .x10 ptr rfl
  have l20 : Loaded c p b := l19.memory rfl
  have p21 := advancePc c.base 20 21 a .x10 ptr rfl
  have ptrB : b.regs.get? .x10 = some ptr := advanceKnown _ _ _ .x10 _ (by decide)
  have reader := read_x10 (prepare c.base 21 b) ptr ((prepareRead (by decide)).trans ptrB)
  have readRow := e.closedLoad s20 l20 21 p21 (.Regidx 10) (.Regidx 5) .x5 id 0 ptr ptr rfl reader
    (Or.inl (Or.inr (Or.inl ⟨n,valid,rfl⟩))) (by simp) (flagsAligned e valid) (fun _ => rfl) (by decide) rfl
  change ClosedStep c p b (advanceRegister c.base 21 b .x5 (mappedBytes (p.view v) ptr 8))
      (observed c.base (siteAt 21) b) ∧
    Stable p s (advanceRegister c.base 21 b .x5 (mappedBytes (p.view v) ptr 8)) ∧
    Loaded c p (advanceRegister c.base 21 b .x5 (mappedBytes (p.view v) ptr 8)) at readRow
  rw [flags] at readRow
  obtain ⟨r21,s21,l21⟩ := readRow
  have obs21 : observed c.base (siteAt 21) b = wrapperEvent c n 21 := by
    change (⟨_, _, (b.regs.get? .x10).map (fun a => _)⟩ : Observation) = _
    rw [ptrB]
    change (⟨_, _, some (false, ptr + 0#64, 8)⟩ : Observation) = _
    rw [BitVec.add_zero]
    rfl
  have p22 := advancePc c.base 21 22 b .x5 value rfl
  have valD : d.regs.get? .x5 = some value := advanceKnown _ _ _ .x5 _ (by decide)
  have mask : (QEvent.RISCV64.executeScalar (siteAt 22).scalar).run (prepare c.base 22 d) =
      .ok (.Retire_Success ()) (put (prepare c.base 22 d) .x6 (value &&& fanoutMask)) := by
    let m := prepare c.base 22 d
    have word := read_x5 m value ((prepareRead (by decide)).trans valD)
    exact Decay.RISCV64.execute_immediate m _ (.Regidx 5) (.Regidx 6) .ANDI value 4 word rfl
  have r22 : ClosedStep c p d f (wrapperEvent c n 22) :=
    e.closedWriteRegister s21 l21 22 p22 .x6 _ (by decide) mask
  have s22 := advance_stable s21 c.base 22 .x6 (value &&& fanoutMask) rfl
  have l22 : Loaded c p f := l21.memory rfl
  have p23 := advancePc c.base 22 23 d .x6 (value &&& fanoutMask) rfl
  let m := prepare c.base 23 f
  have stableM : Stable p s m := s22.put .nextPC _ rfl
  have pcM := (prepareRead (base := c.base) (i := 23) (by decide)).trans p23
  have valueM := read_x6 m (value &&& fanoutMask)
    ((prepareRead (by decide)).trans (advanceKnown _ _ _ .x6 _ (by decide)))
  have target : sitePC c.base 23 + sign_extend (m := 64) (22#13) = sitePC c.base 29 := by
    change c.base + 62#64 + 22#64 = c.base + 84#64
    rw [BitVec.add_assoc]
    rfl
  have even : Sail.BitVec.access (sitePC c.base 23 + sign_extend (m := 64) (22#13)) 0 = 0#1 := by
    rw [target]
    exact aligned_offset c.base e.textEven 84 (by decide)
  let chosen := if member value then m else put m .nextPC (sitePC c.base 29)
  have select : branchTaken .BEQ (value &&& fanoutMask) (regval_from_reg zero_reg) = !(member value) := by
    change branchTaken .BEQ (value &&& fanoutMask) 0#64 = _
    simp [branchTaken, member, bne]
  have branch : ∀ writes : List Peer, (∀ w ∈ writes, PeerSafe c p w.1) →
      (QEvent.RISCV64.executeScalar (siteAt 23).scalar).run (applyPeerWrites m writes) =
      .ok (.Retire_Success ()) (applyPeerWrites (chosen) writes) := by
    intro writes safe
    have profW := e.profile _ (stableM.trans (Stable.peers m writes (fun w hw => (safe w hw).1)))
    change (execute_BTYPE (22#13) (.Regidx 0) (.Regidx 6) .BEQ).run (applyPeerWrites m writes) = _
    rw [Decay.RISCV64.execute_branch _ _ _ _ _ _ _ _ (by rw [applyPeerWrites_regs]; exact pcM)
      (Commutes.readX _ valueM writes) rfl even profW.compressed,
      select, target]
    cases isMember : member value <;> simp [chosen,isMember,peerPut]
  have next : chosen.regs.get? .nextPC = some (markedTarget c n) := by
    have nextSequential : sequential c.base 23 = sitePC c.base 24 := by
      change c.base + 62#64 + 4#64 = c.base + 66#64
      rw [BitVec.add_assoc]
      rfl
    cases has : member (c.request.flags n)
    · simpa [chosen, value, markedTarget, has] using read_put m .nextPC (sitePC c.base 29)
    · simpa [chosen, value, markedTarget, has, m, prepare, nextSequential] using read_put f .nextPC (sequential c.base 23)
  let t := put chosen .PC (markedTarget c n)
  have r23 : ClosedStep c p f t (wrapperEvent c n 23) :=
    e.closedRetire s22 l22 23 p23 branch _ next
  have stableT : Stable p s t := by
    unfold t chosen
    split
    · exact stableM.put .PC _ rfl
    · exact (stableM.put .nextPC _ rfl).put .PC _ rfl
  have mem : t.mem = v.mem := by
    unfold t chosen
    split <;> rfl
  have branchOther (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) :
      t.regs.get? r = f.regs.get? r := by
    unfold t chosen
    rw [read_put_other _ _ _ _ pc]
    split
    · exact prepareRead next
    · rw [read_put_other _ _ _ _ next]
      exact prepareRead next
  have flagsT : t.regs.get? .x5 = some value :=
    (branchOther .x5 (by decide) (by decide)).trans
      ((advanceRegOther _ _ _ _ _ (by decide) (by decide) (by decide)).trans valD)
  have ptrT : t.regs.get? .x10 = some ptr :=
    (branchOther .x10 (by decide) (by decide)).trans
      ((advanceRegOther _ _ _ _ _ (by decide) (by decide) (by decide)).trans
        ((advanceRegOther _ _ _ _ _ (by decide) (by decide) (by decide)).trans ptrB))
  refine ⟨t, ⟨.next (obs19 ▸ r19) (.next r20 (.next (obs21 ▸ r21) (.next r22 (.next r23 (.done _))))),
    stableT,l22.memory mem,read_put _ _ _,flagsT,ptrT,mem,?_⟩⟩
  intro r noPC noNext noWord noMask noPtr
  exact (branchOther _ noPC noNext).trans
    ((advanceRegOther _ _ _ _ _ noPC noNext noMask).trans
      ((advanceRegOther _ _ _ _ _ noPC noNext noWord).trans
        ((advanceRegOther _ _ _ _ _ noPC noNext noPtr).trans (advanceRegOther _ _ _ _ _ noPC noNext noWord))))

end Libp2p.FanoutClearTopic.RISCV64
