import Proofs.FanoutClearTopicRISCV64Row

noncomputable section
namespace Libp2p.FanoutClearTopic.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation)
open VarintLength.RISCV64 (patchWord region_contains_offset)
open ConnHandle.RISCV64 (read_x5 read_x10)

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false

theorem stateWordSpan {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s) (o : Nat)
    (fit : o + 8 ≤ c.request.bytes) :
    Span c.state (address c.request.state o) 8 := by
  intro j hj
  unfold address
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact region_contains_offset c.state e.geometry.stateSpan _ (by change o+j < c.request.bytes; omega)

theorem stateWordsApart {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s)
    (a b : Nat) (fitsA : a+8 ≤ c.request.bytes) (fitsB : b+8 ≤ c.request.bytes)
    (separate : a+8 ≤ b ∨ b+8 ≤ a) :
    ∀ i < 8, ∀ j < 8, p.physical (address (address c.request.state a) i) ≠
      p.physical (address (address c.request.state b) j) := by
  intro i hi j hj
  apply e.injectiveState _ _ (stateWordSpan e a fitsA i hi) (stateWordSpan e b fitsB j hj)
  intro same
  unfold address at same
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add] at same
  have eq := congrArg BitVec.toNat ((BitVec.add_right_inj c.request.state).mp same)
  have room := e.geometry.stateSpan
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a + i < 2^64),
    Nat.mod_eq_of_lt (by omega : b + j < 2^64)] at eq
  omega

def afterFlags (c : Call) (p : Mapping) (s : Machine) (n : Nat) : Machine :=
  patchWord s (p.physical (c.request.flagsAddress n)) (clear (c.request.flags n))

def afterCount (c : Call) (p : Mapping) (s : Machine) (n : Nat) : Machine :=
  patchWord (afterFlags c p s n) (p.physical c.request.countAddress)
    (BitVec.ofNat 64 (c.request.remaining (n+1)))

structure Cleared (c : Call) (p : Mapping) (s t u : Machine) (n : Nat) : Prop where
  run : ClosedRun c p ([24,25,26,27,28].map (wrapperEvent c n)) t u
  stable : Stable p s u
  loaded : Loaded c p u
  pc : u.regs.get? .PC = some (sitePC c.base 29)
  memory : u.mem = (afterCount c p t n).mem
  registers : ∀ r : Register, r ≠ .PC → r ≠ .nextPC → r ≠ .x5 → u.regs.get? r = t.regs.get? r

theorem clearMarked {c : Call} {p : Mapping} {s v t : Machine} {n : Nat} (e : Entry c p s)
    (look : Inspected c p s v t n) (valid : n < c.request.peers)
    (marked : member (c.request.flags n) = true)
    (topic : t.regs.get? .x18 = some (address c.request.state c.request.topicOffset))
    (count : mappedBytes (p.view t) c.request.countAddress 8 = BitVec.ofNat 64 (c.request.remaining n)) :
    ∃ u, Cleared c p s t u n := by
  let a := advanceRegister c.base 24 t .x5 (clear (c.request.flags n))
  let b := storeAdvanced p c.base 25 a (c.request.flagsAddress n) (clear (c.request.flags n))
  let d := advanceRegister c.base 26 b .x5 (BitVec.ofNat 64 (c.request.remaining n))
  let f := advanceRegister c.base 27 d .x5 (BitVec.ofNat 64 (c.request.remaining (n+1)))
  let u := storeAdvanced p c.base 28 f c.request.countAddress (BitVec.ofNat 64 (c.request.remaining (n+1)))
  have p24 : t.regs.get? .PC = some (sitePC c.base 24) := by simpa [markedTarget, marked] using look.pc
  have mask : (QEvent.RISCV64.executeScalar (siteAt 24).scalar).run (prepare c.base 24 t) =
      .ok (.Retire_Success ()) (put (prepare c.base 24 t) .x5 (clear (c.request.flags n))) := by
    let m := prepare c.base 24 t
    have word := read_x5 m _ ((prepareRead (by decide)).trans look.flags)
    exact Decay.RISCV64.execute_immediate m _ (.Regidx 5) (.Regidx 5) .ANDI (c.request.flags n) (-5#12) word rfl
  have r24 : ClosedStep c p t a (wrapperEvent c n 24) :=
    e.closedWriteRegister look.stable look.loaded 24 p24 .x5 _ (by decide) mask
  have s24 := advance_stable look.stable c.base 24 .x5 (clear (c.request.flags n)) rfl
  have l24 : Loaded c p a := look.loaded.memory rfl
  have p25 := advancePc c.base 24 25 t .x5 (clear (c.request.flags n)) rfl
  have flagA : a.regs.get? .x5 = some (clear (c.request.flags n)) := advanceKnown _ _ _ .x5 _ (by decide)
  have ptrA : a.regs.get? .x10 = some (c.request.flagsAddress n) :=
    (advanceRegOther _ _ _ _ _ (by decide) (by decide) (by decide)).trans look.pointer
  have putFlags := e.closedStore s24 l24 25 p25 (.Regidx 5) (.Regidx 10) 0
    (clear (c.request.flags n)) (c.request.flagsAddress n) (c.request.flagsAddress n) rfl
    (read_x5 _ _ ((prepareRead (by decide)).trans flagA))
    (read_x10 _ _ ((prepareRead (by decide)).trans ptrA)) (by simp)
    (Or.inr (Or.inl ⟨n,valid,rfl⟩)) (flagsAligned e valid)
  obtain ⟨r25,s25,l25⟩ := putFlags
  have obs25 : observed c.base (siteAt 25) a = wrapperEvent c n 25 := by
    change (⟨_, _, (a.regs.get? .x10).map (fun sp => (true, sp + 0#64, 8))⟩ : Observation) = _
    rw [ptrA]
    rw [Option.map_some,BitVec.add_zero]
    rfl
  have p26 : b.regs.get? .PC = some (sitePC c.base 26) := by
    have next : sequential c.base 25 = sitePC c.base 26 := by
      change c.base + 70#64 + 4#64 = c.base + 74#64
      rw [BitVec.add_assoc]
      rfl
    rw [← next]
    exact read_put _ _ _
  have topicA : a.regs.get? .x18 = some (address c.request.state c.request.topicOffset) :=
    (advanceRegOther _ _ _ _ _ (by decide) (by decide) (by decide)).trans topic
  have topicB : b.regs.get? .x18 = some (address c.request.state c.request.topicOffset) :=
    (storeOther _ _ _ _ _ _ (by decide) (by decide)).trans topicA
  have countClear : mappedBytes (p.view b) c.request.countAddress 8 = BitVec.ofNat 64 (c.request.remaining n) := by
    change mappedBytes (p.view (afterFlags c p t n)) c.request.countAddress 8 = _
    refine (e.unchanged (t := t) (Or.inr (Or.inl ⟨n,valid,rfl⟩)) _ ?_).trans count
    exact stateWordsApart e (c.request.topicOffset + fanoutCountField) (c.request.flagsOffset n)
      (countFits e.geometry) (flagsFits e.geometry valid) (countOutsideRow e.geometry valid)
  have effective : address c.request.state c.request.topicOffset + (296#12).signExtend 64 =
      c.request.countAddress := by
    change c.request.state + BitVec.ofNat 64 c.request.topicOffset + 296#64 = _
    unfold Input.countAddress address fanoutCountField
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  have getCount := e.closedLoad s25 l25 26 p26 (.Regidx 18) (.Regidx 5) .x5 id 296
    (address c.request.state c.request.topicOffset) c.request.countAddress rfl
    (readX18 _ _ ((prepareRead (by decide)).trans topicB)) (Or.inl (Or.inr (Or.inr rfl)))
    effective (countAligned e) (fun _ => rfl) (by decide) rfl
  change ClosedStep c p b (advanceRegister c.base 26 b .x5 (mappedBytes (p.view b) c.request.countAddress 8))
    (observed c.base (siteAt 26) b) ∧ _ at getCount
  rw [countClear] at getCount
  obtain ⟨r26,s26,l26⟩ := getCount
  have obs26 : observed c.base (siteAt 26) b = wrapperEvent c n 26 := by
    change (⟨_, _, (b.regs.get? .x18).map (fun a => (false,a + (296#12).signExtend 64,8))⟩ : Observation) = _
    rw [topicB, Option.map_some, effective]
    rfl
  have p27 := advancePc c.base 26 27 b .x5 (BitVec.ofNat 64 (c.request.remaining n)) rfl
  have countD : d.regs.get? .x5 = some (BitVec.ofNat 64 (c.request.remaining n)) :=
    advanceKnown _ _ _ .x5 _ (by decide)
  have decWord : BitVec.ofNat 64 (c.request.remaining n) + (-1#64) =
      BitVec.ofNat 64 (c.request.remaining (n+1)) := by
    rw [← BitVec.sub_eq_add_neg]
    exact remainingDecrement valid marked
  have sub : (QEvent.RISCV64.executeScalar (siteAt 27).scalar).run (prepare c.base 27 d) =
      .ok (.Retire_Success ()) (put (prepare c.base 27 d) .x5 (BitVec.ofNat 64 (c.request.remaining (n+1)))) := by
    let m := prepare c.base 27 d
    have known := read_x5 m _ ((prepareRead (by decide)).trans countD)
    refine ShellSize.RISCV64.execute_addi m _ (.Regidx 5) (.Regidx 5) (-1#12)
      (BitVec.ofNat 64 (c.request.remaining n)) known ?_
    change (wX_bits (.Regidx 5) (BitVec.ofNat 64 (c.request.remaining n) + (-1#64))).run m = _
    rw [decWord]
    rfl
  have r27 : ClosedStep c p d f (wrapperEvent c n 27) :=
    e.closedWriteRegister s26 l26 27 p27 .x5 _ (by decide) sub
  have s27 := advance_stable s26 c.base 27 .x5 (BitVec.ofNat 64 (c.request.remaining (n+1))) rfl
  have l27 : Loaded c p f := l26.memory rfl
  have p28 := advancePc c.base 27 28 d .x5 (BitVec.ofNat 64 (c.request.remaining (n+1))) rfl
  have countF : f.regs.get? .x5 = some (BitVec.ofNat 64 (c.request.remaining (n+1))) :=
    advanceKnown _ _ _ .x5 _ (by decide)
  have topicF : f.regs.get? .x18 = some (address c.request.state c.request.topicOffset) :=
    (advanceRegOther _ _ _ _ _ (by decide) (by decide) (by decide)).trans
      ((advanceRegOther _ _ _ _ _ (by decide) (by decide) (by decide)).trans topicB)
  have putCount := e.closedStore s27 l27 28 p28 (.Regidx 5) (.Regidx 18) 296
    (BitVec.ofNat 64 (c.request.remaining (n+1))) (address c.request.state c.request.topicOffset)
    c.request.countAddress rfl (read_x5 _ _ ((prepareRead (by decide)).trans countF))
    (readX18 _ _ ((prepareRead (by decide)).trans topicF)) effective (Or.inr (Or.inr rfl)) (countAligned e)
  obtain ⟨r28,s28,l28⟩ := putCount
  have obs28 : observed c.base (siteAt 28) f = wrapperEvent c n 28 := by
    change (⟨_, _, (f.regs.get? .x18).map (fun a => (true,a + (296#12).signExtend 64,8))⟩ : Observation) = _
    rw [topicF, Option.map_some, effective]
    rfl
  refine ⟨u, ⟨.next r24 (.next (obs25 ▸ r25) (.next (obs26 ▸ r26) (.next r27 (.next (obs28 ▸ r28) (.done _))))),
    s28,l28,?_,rfl,?_⟩⟩
  · have next : sequential c.base 28 = sitePC c.base 29 := by
      change c.base + 80#64 + 4#64 = c.base + 84#64
      rw [BitVec.add_assoc]
      rfl
    rw [← next]
    exact read_put _ _ _
  · intro r noPC noNext noWord
    exact (storeOther _ _ _ _ _ _ noPC noNext).trans
      ((advanceRegOther _ _ _ _ _ noPC noNext noWord).trans
        ((advanceRegOther _ _ _ _ _ noPC noNext noWord).trans
          ((storeOther _ _ _ _ _ _ noPC noNext).trans (advanceRegOther _ _ _ _ _ noPC noNext noWord))))

end Libp2p.FanoutClearTopic.RISCV64
