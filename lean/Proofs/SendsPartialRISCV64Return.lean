import Proofs.SendsPartialRISCV64Topic
import Proofs.PartialFlagsRISCV64Setup
import Proofs.RoomRISCV64Steps

namespace Libp2p.SendsPartial.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation applyPeerWrites_regs put_peers)
open VarintLength.RISCV64 (applyPeerWrites patchWord patchWord_mem_congr address_offset region_contains_offset)
open ShellSize.RISCV64 (execute_addi execute_add execute_andi)

set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

theorem topic_word_address {c : Call} {p : Placement} {s : Machine} (_e : Entry c p s) :
    c.state + topicOffset c + 8#64 = c.topicWord := by
  unfold Call.topicWord PartialFlags.offset topicOffset topicFlagsOffset
  rw [BitVec.ofNat_add, BitVec.add_assoc]

theorem topic_field_span {c : Call} {p : Placement} {s : Machine} (e : Entry c p s) :
    Span c.stateRegion c.topicWord 8 :=
  region_word (e.valid c.stateRegion (by simp [Call.regions])) _ (flagsWithinTopic e.layout)

private theorem topic_field_word {c : Call} {p : Placement} {s t u : Machine} (e : Entry c p s)
    (r : TopicReturned c p s t u) : mappedBytes (p.view u) c.topicWord 8 = c.input.topicFlags := by
  have first := word_mem (p := p) (a := c.topicWord) r.memory
  refine first.trans (Eq.trans (b := mappedBytes (p.view (flagsMem c p s)) c.topicWord 8) ?_ ?_)
  · exact e.unchanged (slot_permitted c 5) _ (fun i hi j hj eq =>
      e.framePhysical c.stateRegion (by simp) _ (slotSpan (e.valid c.frame (by simp [Call.regions])) 5 j hj)
        _ (topic_field_span e i hi) eq.symm)
  · have value := flags_word e (t := flagsMem c p s) rfl c.stateRegion
      (e.framePhysical _ (by simp)) (topic_field_span e)
    unfold Input.topicFlags
    rw [e.stateInput]
    exact value

private theorem topic_field_aligned {c : Call} {p : Placement} {s : Machine} (e : Entry c p s) :
    c.topicWord.toNat % 8 = 0 := by
  unfold Call.topicWord PartialFlags.offset
  apply aligned_offset
  · exact e.stateInput ▸ e.layout.partialFlags.stateAligned
  · have h := TopicAt.aligned e.layout.topics c.input.topic.toNat
    change (TopicAt.slotOffset c.input.topicTable.toNat c.input.topic.toNat + 8) % 8 = 0
    omega

private theorem returnedFlagsWord {c : Call} {p : Placement} {s : Machine} (e : Entry c p s) :
    mappedBytes (p.view (topicMem c p s)) (c.slot 4) 8 = c.flagsInput.result :=
  (preserveSlot e 4 5 (by decide) _ _).trans (writeSlot e 4 _ _)

private theorem returnedOutputWord {c : Call} {p : Placement} {s : Machine} (e : Entry c p s) :
    mappedBytes (p.view (topicMem c p s)) (c.slot 3) 8 = c.output :=
  (preserveSlot e 3 5 (by decide) _ _).trans ((preserveSlot e 3 4 (by decide) _ _).trans (writeSlot e 3 _ _))

private theorem returnedLinkWord {c : Call} {p : Placement} {s : Machine} (e : Entry c p s) :
    mappedBytes (p.view (topicMem c p s)) (c.slot 0) 8 = c.stop :=
  (preserveSlot e 0 5 (by decide) _ _).trans ((preserveSlot e 0 4 (by decide) _ _).trans
    ((preserveSlot e 0 3 (by decide) _ _).trans ((preserveSlot e 0 2 (by decide) _ _).trans
      ((preserveSlot e 0 1 (by decide) _ _).trans (writeSlot e 0 _ _)))))

private theorem result_word (c : Call) :
    ((c.input.topicFlags >>> (2 : Nat)) &&& (c.flagsInput.result >>> (1 : Nat))) &&& 1#64 =
      c.input.outcome := by
  rw [BitVec.and_comm (c.input.topicFlags >>> (2 : Nat)) _]
  exact resultFromCallees c.input.enabled c.input.capability c.input.subscription c.input.topicFlags

def redirect (c : Call) (i : Fin 27) (s : Machine) (pc : Address) : Machine :=
  put (put (prepare c.base i s) .nextPC pc) .PC pc

private theorem return_edge {c : Call} {p : Placement} {s t : Machine} (e : Entry c p s)
    (a : AtSite c p s t 26) (link : t.regs.get? .x1 = some c.stop) :
    ClosedStep c p 26 t (redirect c 26 t c.stop) := by
  refine ⟨rfl, ?_⟩
  intro writes safe
  let u := applyPeerWrites t writes
  let m := prepare c.base 26 u
  have stable := a.stable.trans (Stable.peers t writes fun w mem => (safe w mem).1)
  have loaded := a.loaded.peers e writes safe
  have pc : u.regs.get? .PC = some (sitePC c.base 26) := by simpa only [u, applyPeerWrites_regs] using a.pc
  have decoded := e.profile m (stable.put .nextPC (sequential c.base 26) rfl)
  have same : m.regs = (prepare c.base 26 t).regs := preparePeers _ _ _ _
  have atRA := read_prepared (base := c.base) (i := 26) (s := t) same (by decide) link
  have next : m.regs.get? .nextPC = some (sequential c.base 26) :=
    (congrArg (fun f => f.get? .nextPC) same).trans (read_put _ _ _)
  have effect := VarintLength.RISCV64.execute_return m c.stop _ atRA next e.stopEven ⟨decoded.1, decoded.2.1⟩
  have ran := (e.ready stable loaded 26 pc).retire effect _ (read_put _ _ _)
  simpa only [redirect, u, m, prepare, put_peers] using ran

private theorem returned_reg {c : Call} {s : Machine} {r : Register}
    (pc : r ≠ .PC) (next : r ≠ .nextPC) :
    (redirect c 26 s c.stop).regs.get? r = s.regs.get? r :=
  (read_put_other _ _ _ _ pc).trans ((read_put_other _ _ _ _ next).trans (prepare_read next))

structure Outcome (c : Call) (p : Placement) (s u t : Machine) : Prop where
  tail : ClosedRun c p u (([12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] : List (Fin 27)).map (wrapperEvent c)) t
  stable : Stable p s t
  pc : t.regs.get? .PC = some c.stop
  sp : t.regs.get? .x2 = some c.stack
  link : t.regs.get? .x1 = some c.stop
  value : t.regs.get? .x10 = some status
  memory : t.mem = (finalState c p s).mem

theorem suffix_run {c : Call} {p : Placement} {s t u : Machine} (e : Entry c p s)
    (r : TopicReturned c p s t u) : ∃ final, Outcome c p s u final := by
  have scene12 : AtSite c p s u 12 := ⟨r.stable,r.loaded,r.pc⟩
  have sp12 := r.sp
  have aligned := frame_aligned e.stackAligned e.stackFits
  have stateWord := (preserveSlot e 1 5 (by decide) (flagsMem c p s) (topicOffset c)).trans (flagsStateWord e)
  have offsetWord := writeSlot e 5 (flagsMem c p s) (topicOffset c)
  let sum := c.state + topicOffset c
  let topicBits := c.input.topicFlags >>> (2 : Nat)
  let peerBits := c.flagsInput.result >>> (1 : Nat)
  let combined := topicBits &&& peerBits
  let a13 := advanceRegister c.base 12 u .x5 c.state
  have step12 : ClosedStep c p 12 u a13 := by
    apply ClosedStep.load e scene12.stable scene12.loaded 12 scene12.pc .x5 c.state id (by decide)
      (.Regidx 2) (.Regidx 5) 8 rfl c.frameBase (c.slot 1) rfl
      (slot_read c 1) (stack_slot c 1 aligned) ((word_mem (p := p) (s := u) r.memory).trans stateWord) (slot_loan e 1)
    · intro m same
      exact (read2 m _ (read_prepared (base := c.base) (i := 12) (s := u) same (by decide) sp12))
    · intro m; rfl
    · change Observation.mk _ _ ((u.regs.get? .x2).map fun a => (false,a + 8#64,8)) = _
      rw [sp12]
      rfl
  have scene13 : AtSite c p s a13 13 := scene12.register .x5 c.state rfl rfl
  have sp13 : a13.regs.get? .x2 = some c.frameBase :=
    (unchanged (i := 12) (r := .x5) _ (by decide) (by decide) (by decide)).trans sp12
  have v5_13 : a13.regs.get? .x5 = some c.state :=
    updated _ (by decide)
  let a14 := advanceRegister c.base 13 a13 .x6 (topicOffset c)
  have step13 : ClosedStep c p 13 a13 a14 := by
    apply ClosedStep.load e scene13.stable scene13.loaded 13 scene13.pc .x6 (topicOffset c) id (by decide)
      (.Regidx 2) (.Regidx 6) 40 rfl c.frameBase (c.slot 5) rfl
      (slot_read c 5) (stack_slot c 5 aligned) ((word_mem (p := p) (s := a13) r.memory).trans offsetWord) (slot_loan e 5)
    · intro m same
      exact (read2 m _ (read_prepared (base := c.base) (i := 13) (s := a13) same (by decide) sp13))
    · intro m; rfl
    · change Observation.mk _ _ ((a13.regs.get? .x2).map fun a => (false,a + 40#64,8)) = _
      rw [sp13]
      rfl
  have scene14 : AtSite c p s a14 14 := scene13.register .x6 (topicOffset c) rfl rfl
  have sp14 : a14.regs.get? .x2 = some c.frameBase :=
    (unchanged (i := 13) (r := .x6) _ (by decide) (by decide) (by decide)).trans sp13
  have v5_14 : a14.regs.get? .x5 = some c.state :=
    (unchanged (i := 13) (r := .x6) _ (by decide) (by decide) (by decide)).trans v5_13
  have v6_14 : a14.regs.get? .x6 = some (topicOffset c) :=
    updated _ (by decide)
  let a15 := advanceRegister c.base 14 a14 .x5 sum
  have step14 : ClosedStep c p 14 a14 a15 := by
    apply ClosedStep.writeRegister e scene14.stable scene14.loaded 14 scene14.pc .x5 sum (by decide) rfl
    intro m same
    exact execute_add m (.Regidx 5) (.Regidx 6) (.Regidx 5) c.state (topicOffset c) _
      (read5 m _ (read_prepared (base := c.base) (i := 14) (s := a14) same (by decide) v5_14))
      (read6 m _ (read_prepared (base := c.base) (i := 14) (s := a14) same (by decide) v6_14)) rfl
  have scene15 : AtSite c p s a15 15 := scene14.register .x5 sum rfl rfl
  have sp15 : a15.regs.get? .x2 = some c.frameBase :=
    (unchanged (i := 14) (r := .x5) _ (by decide) (by decide) (by decide)).trans sp14
  have v5_15 : a15.regs.get? .x5 = some sum :=
    updated _ (by decide)
  have v6_15 : a15.regs.get? .x6 = some (topicOffset c) :=
    (unchanged (i := 14) (r := .x5) _ (by decide) (by decide) (by decide)).trans v6_14
  let a16 := advanceRegister c.base 15 a15 .x5 c.input.topicFlags
  have step15 : ClosedStep c p 15 a15 a16 := by
    apply ClosedStep.load e scene15.stable scene15.loaded 15 scene15.pc .x5 c.input.topicFlags id (by decide)
      (.Regidx 5) (.Regidx 5) 8 rfl sum c.topicWord (topic_word_address e)
      (.inr (.inl rfl)) (topic_field_aligned e) ((word_mem (p := p) (s := a15) (t := u) rfl).trans (topic_field_word e r)) ⟨c.stateRegion,by simp [Call.regions],topic_field_span e⟩
    · intro m same
      exact (read5 m _ (read_prepared (base := c.base) (i := 15) (s := a15) same (by decide) v5_15))
    · intro m; rfl
    · change Observation.mk _ _ ((a15.regs.get? .x5).map fun a => (false,a + 8#64,8)) = _
      rw [v5_15]
      change Observation.mk _ _ (some (false,sum + 8#64,8)) = _
      rw [topic_word_address e]; rfl
  have scene16 : AtSite c p s a16 16 := scene15.register .x5 c.input.topicFlags rfl rfl
  have sp16 : a16.regs.get? .x2 = some c.frameBase :=
    (unchanged (i := 15) (r := .x5) _ (by decide) (by decide) (by decide)).trans sp15
  have v5_16 : a16.regs.get? .x5 = some c.input.topicFlags :=
    updated _ (by decide)
  have v6_16 : a16.regs.get? .x6 = some (topicOffset c) :=
    (unchanged (i := 15) (r := .x5) _ (by decide) (by decide) (by decide)).trans v6_15
  let a17 := advanceRegister c.base 16 a16 .x5 topicBits
  have step16 : ClosedStep c p 16 a16 a17 := by
    apply ClosedStep.writeRegister e scene16.stable scene16.loaded 16 scene16.pc .x5 topicBits (by decide) rfl
    intro m same
    exact PartialFlags.RISCV64.shift_right m (.Regidx 5) (.Regidx 5) 2 c.input.topicFlags
      (read5 m _ (read_prepared (base := c.base) (i := 16) (s := a16) same (by decide) v5_16)) _ rfl
  have scene17 : AtSite c p s a17 17 := scene16.register .x5 topicBits rfl rfl
  have sp17 : a17.regs.get? .x2 = some c.frameBase :=
    (unchanged (i := 16) (r := .x5) _ (by decide) (by decide) (by decide)).trans sp16
  have v5_17 : a17.regs.get? .x5 = some topicBits :=
    updated _ (by decide)
  have v6_17 : a17.regs.get? .x6 = some (topicOffset c) :=
    (unchanged (i := 16) (r := .x5) _ (by decide) (by decide) (by decide)).trans v6_16
  let a18 := advanceRegister c.base 17 a17 .x6 c.flagsInput.result
  have step17 : ClosedStep c p 17 a17 a18 := by
    apply ClosedStep.load e scene17.stable scene17.loaded 17 scene17.pc .x6 c.flagsInput.result id (by decide)
      (.Regidx 2) (.Regidx 6) 32 rfl c.frameBase (c.slot 4) rfl
      (slot_read c 4) (stack_slot c 4 aligned) ((word_mem (p := p) (s := a17) r.memory).trans (returnedFlagsWord e)) (slot_loan e 4)
    · intro m same
      exact (read2 m _ (read_prepared (base := c.base) (i := 17) (s := a17) same (by decide) sp17))
    · intro m; rfl
    · change Observation.mk _ _ ((a17.regs.get? .x2).map fun a => (false,a + 32#64,8)) = _
      rw [sp17]
      rfl
  have scene18 : AtSite c p s a18 18 := scene17.register .x6 c.flagsInput.result rfl rfl
  have sp18 : a18.regs.get? .x2 = some c.frameBase :=
    (unchanged (i := 17) (r := .x6) _ (by decide) (by decide) (by decide)).trans sp17
  have v5_18 : a18.regs.get? .x5 = some topicBits :=
    (unchanged (i := 17) (r := .x6) _ (by decide) (by decide) (by decide)).trans v5_17
  have v6_18 : a18.regs.get? .x6 = some c.flagsInput.result :=
    updated _ (by decide)
  let a19 := advanceRegister c.base 18 a18 .x6 peerBits
  have step18 : ClosedStep c p 18 a18 a19 := by
    apply ClosedStep.writeRegister e scene18.stable scene18.loaded 18 scene18.pc .x6 peerBits (by decide) rfl
    intro m same
    exact PartialFlags.RISCV64.shift_right m (.Regidx 6) (.Regidx 6) 1 c.flagsInput.result
      (read6 m _ (read_prepared (base := c.base) (i := 18) (s := a18) same (by decide) v6_18)) _ rfl
  have scene19 : AtSite c p s a19 19 := scene18.register .x6 peerBits rfl rfl
  have sp19 : a19.regs.get? .x2 = some c.frameBase :=
    (unchanged (i := 18) (r := .x6) _ (by decide) (by decide) (by decide)).trans sp18
  have v5_19 : a19.regs.get? .x5 = some topicBits :=
    (unchanged (i := 18) (r := .x6) _ (by decide) (by decide) (by decide)).trans v5_18
  have v6_19 : a19.regs.get? .x6 = some peerBits :=
    updated _ (by decide)
  let a20 := advanceRegister c.base 19 a19 .x5 combined
  have step19 : ClosedStep c p 19 a19 a20 := by
    apply ClosedStep.writeRegister e scene19.stable scene19.loaded 19 scene19.pc .x5 combined (by decide) rfl
    intro m same
    exact Room.RISCV64.execute_and m _ (.Regidx 5) (.Regidx 6) (.Regidx 5) topicBits peerBits
      (read5 m _ (read_prepared (base := c.base) (i := 19) (s := a19) same (by decide) v5_19))
      (read6 m _ (read_prepared (base := c.base) (i := 19) (s := a19) same (by decide) v6_19)) rfl
  have scene20 : AtSite c p s a20 20 := scene19.register .x5 combined rfl rfl
  have sp20 : a20.regs.get? .x2 = some c.frameBase :=
    (unchanged (i := 19) (r := .x5) _ (by decide) (by decide) (by decide)).trans sp19
  have v5_20 : a20.regs.get? .x5 = some combined :=
    updated _ (by decide)
  let a21 := advanceRegister c.base 20 a20 .x5 c.input.outcome
  have step20 : ClosedStep c p 20 a20 a21 := by
    apply ClosedStep.writeRegister e scene20.stable scene20.loaded 20 scene20.pc .x5 c.input.outcome (by decide) rfl
    intro m same
    apply execute_andi m _ (.Regidx 5) (.Regidx 5) 1 combined (read5 m _ (read_prepared (base := c.base) (i := 20) (s := a20) same (by decide) v5_20))
    change (wX_bits (.Regidx 5) (combined &&& 1#64)).run m = _
    rw [show combined &&& 1#64 = c.input.outcome from result_word c]
    rfl
  have scene21 : AtSite c p s a21 21 := scene20.register .x5 c.input.outcome rfl rfl
  have sp21 : a21.regs.get? .x2 = some c.frameBase :=
    (unchanged (i := 20) (r := .x5) _ (by decide) (by decide) (by decide)).trans sp20
  have v5_21 : a21.regs.get? .x5 = some c.input.outcome :=
    updated _ (by decide)
  let a22 := advanceRegister c.base 21 a21 .x12 c.output
  have step21 : ClosedStep c p 21 a21 a22 := by
    apply ClosedStep.load e scene21.stable scene21.loaded 21 scene21.pc .x12 c.output id (by decide)
      (.Regidx 2) (.Regidx 12) 24 rfl c.frameBase (c.slot 3) rfl
      (slot_read c 3) (stack_slot c 3 aligned) ((word_mem (p := p) (s := a21) r.memory).trans (returnedOutputWord e)) (slot_loan e 3)
    · intro m same
      exact (read2 m _ (read_prepared (base := c.base) (i := 21) (s := a21) same (by decide) sp21))
    · intro m; rfl
    · change Observation.mk _ _ ((a21.regs.get? .x2).map fun a => (false,a + 24#64,8)) = _
      rw [sp21]
      rfl
  have scene22 : AtSite c p s a22 22 := scene21.register .x12 c.output rfl rfl
  have sp22 : a22.regs.get? .x2 = some c.frameBase :=
    (unchanged (i := 21) (r := .x12) _ (by decide) (by decide) (by decide)).trans sp21
  have v5_22 : a22.regs.get? .x5 = some c.input.outcome :=
    (unchanged (i := 21) (r := .x12) _ (by decide) (by decide) (by decide)).trans v5_21
  have v12_22 : a22.regs.get? .x12 = some c.output :=
    updated _ (by decide)
  let a23 := storeAdvanced p c.base 22 a22 c.output c.input.outcome
  have step22 : ClosedStep c p 22 a22 a23 := by
    apply ClosedStep.store e scene22.stable scene22.loaded 22 scene22.pc
      (.Regidx 5) (.Regidx 12) 0 rfl c.output c.output (BitVec.add_zero _) (.inl rfl)
      (e.outputInput ▸ e.layout.partialFlags.outputAligned) c.input.outcome
    · intro m same; exact (read12 m _ (read_prepared (base := c.base) (i := 22) (s := a22) same (by decide) v12_22))
    · intro m same; exact (read5 m _ (read_prepared (base := c.base) (i := 22) (s := a22) same (by decide) v5_22))
    · change Observation.mk _ _ ((a22.regs.get? .x12).map fun a => (true,a,8)) = _
      rw [v12_22]
      rfl
  have scene23 : AtSite c p s a23 23 := scene22.store e _ _ (.inl rfl) rfl
  have sp23 : a23.regs.get? .x2 = some c.frameBase :=
    (stored_reg (i := 22) (r := .x2) _ _ (by decide) (by decide)).trans sp22
  let a24 := advanceRegister c.base 23 a23 .x10 status
  have step23 : ClosedStep c p 23 a23 a24 := by
    apply ClosedStep.writeRegister e scene23.stable scene23.loaded 23 scene23.pc .x10 status (by decide) rfl
    intro m _
    rfl
  have scene24 : AtSite c p s a24 24 := scene23.register .x10 status rfl rfl
  have sp24 : a24.regs.get? .x2 = some c.frameBase :=
    (unchanged (i := 23) (r := .x10) _ (by decide) (by decide) (by decide)).trans sp23
  have v10_24 : a24.regs.get? .x10 = some status :=
    updated _ (by decide)
  let a25 := advanceRegister c.base 24 a24 .x1 c.stop
  have step24 : ClosedStep c p 24 a24 a25 := by
    apply ClosedStep.load e scene24.stable scene24.loaded 24 scene24.pc .x1 c.stop id (by decide)
      (.Regidx 2) (.Regidx 1) 0 rfl c.frameBase (c.slot 0) rfl
      (slot_read c 0) (stack_slot c 0 aligned) (by
        refine (word_mem (p := p) (s := a24) (t := a23) rfl).trans ?_
        refine (word_mem (stored_mem (p := p) (base := c.base) (i := 22) (s := a22) c.output c.input.outcome)).trans ?_
        refine Eq.trans (e.unchanged (Or.inl rfl) c.input.outcome ?_) ((word_mem r.memory).trans (returnedLinkWord e))
        intro j hj k hk
        exact e.framePhysical c.outputRegion (by simp) _
          (slotSpan (e.valid c.frame (by simp [Call.regions])) 0 j hj) _
          (region_contains_offset _ (e.valid c.outputRegion (by simp [Call.regions])) k hk)) (slot_loan e 0)
    · intro m same
      exact (read2 m _ (read_prepared (base := c.base) (i := 24) (s := a24) same (by decide) sp24))
    · intro m; rfl
    · change Observation.mk _ _ ((a24.regs.get? .x2).map fun a => (false,a,8)) = _
      rw [sp24]
      simp [wrapperEvent, Call.slot, BitVec.add_zero]
  have scene25 : AtSite c p s a25 25 := scene24.register .x1 c.stop rfl rfl
  have sp25 : a25.regs.get? .x2 = some c.frameBase :=
    (unchanged (i := 24) (r := .x1) _ (by decide) (by decide) (by decide)).trans sp24
  have v10_25 : a25.regs.get? .x10 = some status :=
    (unchanged (i := 24) (r := .x1) _ (by decide) (by decide) (by decide)).trans v10_24
  have v1_25 : a25.regs.get? .x1 = some c.stop :=
    updated _ (by decide)
  let a26 := advanceRegister c.base 25 a25 .x2 c.stack
  have step25 : ClosedStep c p 25 a25 a26 := by
    apply ClosedStep.writeRegister e scene25.stable scene25.loaded 25 scene25.pc .x2 c.stack (by decide) rfl
    intro m same
    have restore : c.frameBase + 48#64 = c.stack := BitVec.sub_add_cancel _ _
    have h := MplexHeader.RISCV64.execute_stack_adjust m c.frameBase 48
      (read_prepared (base := c.base) (i := 25) (s := a25) same (by decide) sp25)
    change (execute_ITYPE 48 (.Regidx 2) (.Regidx 2) .ADDI).run m = _
    exact h.trans (congrArg (fun x => EStateM.Result.ok (ExecutionResult.Retire_Success ()) (put m .x2 x)) restore)
  have scene26 : AtSite c p s a26 26 := scene25.register .x2 c.stack rfl rfl
  have v10_26 : a26.regs.get? .x10 = some status :=
    (unchanged (i := 25) (r := .x2) _ (by decide) (by decide) (by decide)).trans v10_25
  have v1_26 : a26.regs.get? .x1 = some c.stop :=
    (unchanged (i := 25) (r := .x2) _ (by decide) (by decide) (by decide)).trans v1_25

  have sp26 : a26.regs.get? .x2 = some c.stack := updated _ (by decide)
  let final := redirect c 26 a26 c.stop
  have step26 := return_edge e scene26 v1_26
  refine ⟨final, ?_, ?_, read_put _ _ _, (returned_reg (by decide) (by decide)).trans sp26,
    (returned_reg (by decide) (by decide)).trans v1_26,
    (returned_reg (by decide) (by decide)).trans v10_26, ?_⟩
  · exact register_chain step12 (register_chain step13 (register_chain step14 (register_chain step15 (register_chain step16 (register_chain step17 (register_chain step18 (register_chain step19 (register_chain step20 (register_chain step21 (register_chain step22 (register_chain step23 (register_chain step24 (register_chain step25 (register_chain step26 (.done final)))))))))))))))
  · exact ((scene26.stable.put .nextPC _ rfl).put .nextPC _ rfl).put .PC _ rfl
  · change (storeAdvanced p c.base 22 a22 c.output c.input.outcome).mem = _
    exact (stored_mem _ _).trans (patchWord_mem_congr _ _ _ _ r.memory)

end Libp2p.SendsPartial.RISCV64
