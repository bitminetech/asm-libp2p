import Proofs.PartialFlagsRISCV64Setup
import Proofs.PartialFlagsRISCV64Interleavings

namespace Libp2p.PartialFlags.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (aligned_offset patchWord patchWord_mem_congr)
open Libp2p.ShellSize.RISCV64 (execute_add execute_multiply execute_andi)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 4000
set_option maxHeartbeats 10000000

private abbrev r : BitVec 5 → regidx := .Regidx

private def Complete (p : Placement) (base state query output stop : Address) (data : CallData)
    (s t : Machine) (events : List Observation) (word : Address) : Prop :=
  ∃ final, ClosedExecution base stop (PeerSafe p base state query output stop data) t events final ∧
    Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧
    final.mem = (patchWord s (p.physical output) word).mem

private theorem from_store {p : Placement} {s t : Machine} {base state query output stop word : Address}
    {data : CallData} (entry : Boundary p s base state query output stop data)
    (stable : Stable p s t) (same : t.mem = s.mem) (pc : t.regs.get? .PC = some (sitePC base 24))
    (value : t.regs.get? .x6 = some word) :
    Complete p base state query output stop data s t
      [projected base data.snapshot 24, projected base data.snapshot 25, projected base data.snapshot 26] word := by
  let saved := stored base (p.physical output) word 24 t
  let clear := writeAdvanced base 25 saved .x10 0#64
  let final := jumpAdvanced base 26 clear stop
  have oldImage := Stable.codeImage same entry.image
  have stableSaved : Stable p s saved := store_stable entry stable 24 word
  have imageSaved : ImageMapped (p.view saved) base := patched_image entry oldImage word
  have savedPC : saved.regs.get? .PC = some (sitePC base 25) := by
    simpa [sequentialTarget, sitePC, siteAt, sites, BitVec.add_assoc] using
      store_pc base (p.physical output) word 24 t
  have write := store_prefix entry stable oldImage 24 pc (r 6) rfl (fun u regs => reg6 u word (by
    rw [regs, prepared_register _ _ _ _ (by decide)]; exact value))
  have outputReg := (stable.registers .x12 rfl).trans entry.outputPointer
  have writeEvent : siteObservation base 24 t = projected base data.snapshot 24 := by
    change event base 24 ((t.regs.get? .x12).map (fun a => (a + 0#64, 8))) =
      event base 24 (some (data.snapshot.output, 8))
    rw [outputReg, entry.outputMatches]
    simp
  have zero : Prefix p base stop state query output data saved [siteObservation base 25 saved] clear :=
    constant_prefix entry stableSaved imageSaved 25 savedPC (r 10) .x10 (by decide) rfl 0 rfl put10
  have stableClear : Stable p s clear := stable_written _ rfl stableSaved
  have pcClear : clear.regs.get? .PC = some (sitePC base 26) := by
    simpa [sequentialTarget, sitePC, siteAt, sites, BitVec.add_assoc] using
      written_pc base 25 saved .x10 0#64
  have leave : Prefix p base stop state query output data clear [siteObservation base 26 clear] final :=
    return_prefix entry stableClear (Stable.codeImage (show clear.mem = saved.mem from rfl) imageSaved) pcClear
  have both := write.append (zero.append leave)
  rw [writeEvent] at both
  refine ⟨final, both [] final (.done final (jump_pc _ _ _ _)), stable_jump stableClear, ?_, ?_⟩
  · rw [show final = jumpAdvanced base 26 clear stop from rfl,
      jump_register _ _ _ _ _ (by decide) (by decide)]
    exact read_written_same _ _ _ _ _ (by decide)
  · exact patchWord_mem_congr _ _ _ _ same

private theorem from_zero {p : Placement} {s t : Machine} {base state query output stop : Address}
    {data : CallData} (entry : Boundary p s base state query output stop data)
    (stable : Stable p s t) (same : t.mem = s.mem) (pc : t.regs.get? .PC = some (sitePC base 23)) :
    Complete p base state query output stop data s t
      ([23, 24, 25, 26].map (projected base data.snapshot)) 0#64 := by
  let a := writeAdvanced base 23 t .x6 0#64
  have loaded := Stable.codeImage same entry.image
  have zero : Prefix p base stop state query output data t [siteObservation base 23 t] a :=
    constant_prefix entry stable loaded 23 pc (r 6) .x6 (by decide) rfl 0 rfl put6
  have nextPC : a.regs.get? .PC = some (sitePC base 24) := by
    simpa [sequentialTarget, sitePC, siteAt, sites, BitVec.add_assoc] using written_pc base 23 t .x6 0#64
  obtain ⟨final, rest, frame, status, mem⟩ := from_store entry (stable_written _ rfl stable) same
    nextPC (read_written_same _ _ _ _ _ (by decide))
  exact ⟨final, zero _ _ rest, frame, status, mem⟩

private theorem from_supported {p : Placement} {s t : Machine} {base state query output stop : Address}
    {data : CallData} (entry : Boundary p s base state query output stop data)
    (stableStart : Stable p s t) (same : t.mem = s.mem)
    (pcStart : t.regs.get? .PC = some (sitePC base 11))
    (knownState : t.regs.get? .x10 = some state) (peerReg : t.regs.get? .x6 = some data.snapshot.peer)
    (enabled : data.snapshot.enabled ≠ 0#64) (supported : negotiated data.snapshot.capability = true)
    :
    Complete p base state query output stop data s t ([11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26].map (projected base data.snapshot)) data.snapshot.result := by
  let d := data.snapshot
  have stateReg : t.regs.get? .x10 = some state := knownState
  have queryReg : t.regs.get? .x11 = some query := (stableStart.registers .x11 rfl).trans entry.queryPointer
  let a11 := writeAdvanced base 11 t .x5 (d.topicCount)
  have stable11 : Stable p s a11 := stable_written _ rfl stableStart
  have pc11 : a11.regs.get? .PC = some (sitePC base 12) := by
    refine (written_pc base 11 t .x5 (d.topicCount)).trans (congrArg some ?_)
    change base + 40#64 + 4#64 = base + 44#64
    simp [BitVec.add_assoc]
  have address11 : (state) + 1352#64 = (offset state stateTopicCountOffset) := by rfl
  have loan11 : Borrowed state query data ((offset state stateTopicCountOffset)) 8 := Borrowed.topicCount enabled supported
  have step11 := field_prefix entry stableStart (Stable.codeImage (show t.mem = _ from same) entry.image) 11 pcStart
    (r 5) (r 10) 1352 rfl address11 loan11 (loanAligned entry loan11)
    (fun (u : Machine) (regs : u.regs = (prepared base 11 t).regs) => reg10 u (state) (by rw [regs, prepared_register _ _ _ _ (by decide)]; exact knownState)) .x5 rfl (by decide) put5
  have value11 : mappedBytes (p.view t) ((offset state stateTopicCountOffset)) 8 = d.topicCount := by
    rw [snapshotAt entry (show t.mem = _ from same), ← address11]
    rw [address11]
    simp [d, Input.enabled, Input.peer, Input.peerTable, Input.capability, Input.topicCount,
      Input.topic, Input.subscriptionTable, Input.subscription, offset, peerQueryOffset, entry.stateMatches, entry.queryMatches]
  rw [value11] at step11
  have event11 : siteObservation base 11 t = projected base d 11 := by
    change event base 11 ((t.regs.get? .x10).map (fun a => (a + 1352#64, 8))) = _
    rw [knownState]
    simp only [Option.map_some, address11]
    simp [projected, d, entry.stateMatches, entry.queryMatches]
  rw [event11] at step11
  have reg10_11 : a11.regs.get? .x10 = some (state) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans knownState
  have reg11_11 : a11.regs.get? .x11 = some (query) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans queryReg
  have reg6_11 : a11.regs.get? .x6 = some (d.peer) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans peerReg
  have reg5_11 : a11.regs.get? .x5 = some (d.topicCount) := read_written_same _ _ _ _ _ (by decide)
  let a12 := writeAdvanced base 12 a11 .x6 ((d.peer) * (d.topicCount))
  have stable12 : Stable p s a12 := stable_written _ rfl stable11
  have pc12 : a12.regs.get? .PC = some (sitePC base 13) := by
    refine (written_pc base 12 a11 .x6 ((d.peer) * (d.topicCount))).trans (congrArg some ?_)
    change base + 44#64 + 4#64 = base + 48#64
    simp [BitVec.add_assoc]
  have step12 : Prefix p base stop state query output data a11 [projected base d 12] a12 := by
    change Prefix p base stop state query output data a11 [siteObservation base 12 a11] a12
    apply write_prefix entry stable11 (Stable.codeImage (show a11.mem = _ from same) entry.image) 12 pc11 .x6 _ (by decide)
    intro writes _
    let u := prepared base 12 (Libp2p.VarintLength.RISCV64.applyPeerWrites a11 writes)
    exact execute_multiply u (r 6) (r 5) (r 6) _ _ _
      ((fun (u : Machine) (regs : u.regs = (prepared base 12 a11).regs) => reg6 u (d.peer) (by rw [regs, prepared_register _ _ _ _ (by decide)]; exact reg6_11)) u (prepared_regs_peers base 12 a11 writes))
      ((fun (u : Machine) (regs : u.regs = (prepared base 12 a11).regs) => reg5 u (d.topicCount) (by rw [regs, prepared_register _ _ _ _ (by decide)]; exact reg5_11)) u (prepared_regs_peers base 12 a11 writes)) (put6 u _)
  have reg10_12 : a12.regs.get? .x10 = some (state) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans reg10_11
  have reg11_12 : a12.regs.get? .x11 = some (query) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans reg11_11
  have reg5_12 : a12.regs.get? .x5 = some (d.topicCount) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans reg5_11
  have reg6_12 : a12.regs.get? .x6 = some ((d.peer) * (d.topicCount)) := read_written_same _ _ _ _ _ (by decide)
  let a13 := writeAdvanced base 13 a12 .x5 (d.topic)
  have stable13 : Stable p s a13 := stable_written _ rfl stable12
  have pc13 : a13.regs.get? .PC = some (sitePC base 14) := by
    refine (written_pc base 13 a12 .x5 (d.topic)).trans (congrArg some ?_)
    change base + 48#64 + 4#64 = base + 52#64
    simp [BitVec.add_assoc]
  have address13 : (query) + 8#64 = (offset query topicQueryOffset) := by rfl
  have loan13 : Borrowed state query data ((offset query topicQueryOffset)) 8 := Borrowed.topic enabled supported
  have step13 := field_prefix entry stable12 (Stable.codeImage (show a12.mem = _ from same) entry.image) 13 pc12
    (r 5) (r 11) 8 rfl address13 loan13 (loanAligned entry loan13)
    (fun (u : Machine) (regs : u.regs = (prepared base 13 a12).regs) => reg11 u (query) (by rw [regs, prepared_register _ _ _ _ (by decide)]; exact reg11_12)) .x5 rfl (by decide) put5
  have value13 : mappedBytes (p.view a12) ((offset query topicQueryOffset)) 8 = d.topic := by
    rw [snapshotAt entry (show a12.mem = _ from same), ← address13]
    rw [address13]
    simp [d, Input.enabled, Input.peer, Input.peerTable, Input.capability, Input.topicCount,
      Input.topic, Input.subscriptionTable, Input.subscription, offset, peerQueryOffset, entry.stateMatches, entry.queryMatches]
  rw [value13] at step13
  have event13 : siteObservation base 13 a12 = projected base d 13 := by
    change event base 13 ((a12.regs.get? .x11).map (fun a => (a + 8#64, 8))) = _
    rw [reg11_12]
    simp only [Option.map_some, address13]
    simp [projected, d, entry.stateMatches, entry.queryMatches]
  rw [event13] at step13
  have reg10_13 : a13.regs.get? .x10 = some (state) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans reg10_12
  have reg11_13 : a13.regs.get? .x11 = some (query) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans reg11_12
  have reg6_13 : a13.regs.get? .x6 = some ((d.peer) * (d.topicCount)) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans reg6_12
  have reg5_13 : a13.regs.get? .x5 = some (d.topic) := read_written_same _ _ _ _ _ (by decide)
  let a14 := writeAdvanced base 14 a13 .x6 (((d.peer) * (d.topicCount)) + (d.topic))
  have stable14 : Stable p s a14 := stable_written _ rfl stable13
  have pc14 : a14.regs.get? .PC = some (sitePC base 15) := by
    refine (written_pc base 14 a13 .x6 (((d.peer) * (d.topicCount)) + (d.topic))).trans (congrArg some ?_)
    change base + 52#64 + 2#64 = base + 54#64
    simp [BitVec.add_assoc]
  have step14 : Prefix p base stop state query output data a13 [projected base d 14] a14 := by
    change Prefix p base stop state query output data a13 [siteObservation base 14 a13] a14
    apply write_prefix entry stable13 (Stable.codeImage (show a13.mem = _ from same) entry.image) 14 pc13 .x6 _ (by decide)
    intro writes _
    let u := prepared base 14 (Libp2p.VarintLength.RISCV64.applyPeerWrites a13 writes)
    exact execute_add u (r 6) (r 5) (r 6) _ _ _
      ((fun (u : Machine) (regs : u.regs = (prepared base 14 a13).regs) => reg6 u ((d.peer) * (d.topicCount)) (by rw [regs, prepared_register _ _ _ _ (by decide)]; exact reg6_13)) u (prepared_regs_peers base 14 a13 writes))
      ((fun (u : Machine) (regs : u.regs = (prepared base 14 a13).regs) => reg5 u (d.topic) (by rw [regs, prepared_register _ _ _ _ (by decide)]; exact reg5_13)) u (prepared_regs_peers base 14 a13 writes)) (put6 u _)
  have reg10_14 : a14.regs.get? .x10 = some (state) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans reg10_13
  have reg11_14 : a14.regs.get? .x11 = some (query) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans reg11_13
  have reg5_14 : a14.regs.get? .x5 = some (d.topic) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans reg5_13
  have reg6_14 : a14.regs.get? .x6 = some (((d.peer) * (d.topicCount)) + (d.topic)) := read_written_same _ _ _ _ _ (by decide)
  let a15 := writeAdvanced base 15 a14 .x6 ((((d.peer) * (d.topicCount)) + (d.topic)) <<< 6)
  have stable15 : Stable p s a15 := stable_written _ rfl stable14
  have pc15 : a15.regs.get? .PC = some (sitePC base 16) := by
    refine (written_pc base 15 a14 .x6 ((((d.peer) * (d.topicCount)) + (d.topic)) <<< 6)).trans (congrArg some ?_)
    change base + 54#64 + 2#64 = base + 56#64
    simp [BitVec.add_assoc]
  have step15 : Prefix p base stop state query output data a14 [projected base d 15] a15 := by
    change Prefix p base stop state query output data a14 [siteObservation base 15 a14] a15
    apply write_prefix entry stable14 (Stable.codeImage (show a14.mem = _ from same) entry.image) 15 pc14 .x6 _ (by decide)
    intro writes _
    let u := prepared base 15 (Libp2p.VarintLength.RISCV64.applyPeerWrites a14 writes)
    have source := (fun (u : Machine) (regs : u.regs = (prepared base 15 a14).regs) => reg6 u (((d.peer) * (d.topicCount)) + (d.topic)) (by rw [regs, prepared_register _ _ _ _ (by decide)]; exact reg6_14)) u (prepared_regs_peers base 15 a14 writes)
    exact shift_left u (r 6) (r 6) 6 _ source _ (put6 u _)
  have reg10_15 : a15.regs.get? .x10 = some (state) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans reg10_14
  have reg11_15 : a15.regs.get? .x11 = some (query) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans reg11_14
  have reg5_15 : a15.regs.get? .x5 = some (d.topic) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans reg5_14
  have reg6_15 : a15.regs.get? .x6 = some ((((d.peer) * (d.topicCount)) + (d.topic)) <<< 6) := read_written_same _ _ _ _ _ (by decide)
  let a16 := writeAdvanced base 16 a15 .x5 (d.subscriptionTable)
  have stable16 : Stable p s a16 := stable_written _ rfl stable15
  have pc16 : a16.regs.get? .PC = some (sitePC base 17) := by
    refine (written_pc base 16 a15 .x5 (d.subscriptionTable)).trans (congrArg some ?_)
    change base + 56#64 + 4#64 = base + 60#64
    simp [BitVec.add_assoc]
  have address16 : (state) + 1360#64 = (offset state stateSubscriptionTableOffset) := by rfl
  have loan16 : Borrowed state query data ((offset state stateSubscriptionTableOffset)) 8 := Borrowed.subscriptionTable enabled supported
  have step16 := field_prefix entry stable15 (Stable.codeImage (show a15.mem = _ from same) entry.image) 16 pc15
    (r 5) (r 10) 1360 rfl address16 loan16 (loanAligned entry loan16)
    (fun (u : Machine) (regs : u.regs = (prepared base 16 a15).regs) => reg10 u (state) (by rw [regs, prepared_register _ _ _ _ (by decide)]; exact reg10_15)) .x5 rfl (by decide) put5
  have value16 : mappedBytes (p.view a15) ((offset state stateSubscriptionTableOffset)) 8 = d.subscriptionTable := by
    rw [snapshotAt entry (show a15.mem = _ from same), ← address16]
    rw [address16]
    simp [d, Input.enabled, Input.peer, Input.peerTable, Input.capability, Input.topicCount,
      Input.topic, Input.subscriptionTable, Input.subscription, offset, peerQueryOffset, entry.stateMatches, entry.queryMatches]
  rw [value16] at step16
  have event16 : siteObservation base 16 a15 = projected base d 16 := by
    change event base 16 ((a15.regs.get? .x10).map (fun a => (a + 1360#64, 8))) = _
    rw [reg10_15]
    simp only [Option.map_some, address16]
    simp [projected, d, entry.stateMatches, entry.queryMatches]
  rw [event16] at step16
  have reg10_16 : a16.regs.get? .x10 = some (state) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans reg10_15
  have reg11_16 : a16.regs.get? .x11 = some (query) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans reg11_15
  have reg6_16 : a16.regs.get? .x6 = some ((((d.peer) * (d.topicCount)) + (d.topic)) <<< 6) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans reg6_15
  have reg5_16 : a16.regs.get? .x5 = some (d.subscriptionTable) := read_written_same _ _ _ _ _ (by decide)
  let a17 := writeAdvanced base 17 a16 .x5 ((d.subscriptionTable) + (state))
  have stable17 : Stable p s a17 := stable_written _ rfl stable16
  have pc17 : a17.regs.get? .PC = some (sitePC base 18) := by
    refine (written_pc base 17 a16 .x5 ((d.subscriptionTable) + (state))).trans (congrArg some ?_)
    change base + 60#64 + 2#64 = base + 62#64
    simp [BitVec.add_assoc]
  have step17 : Prefix p base stop state query output data a16 [projected base d 17] a17 := by
    change Prefix p base stop state query output data a16 [siteObservation base 17 a16] a17
    apply write_prefix entry stable16 (Stable.codeImage (show a16.mem = _ from same) entry.image) 17 pc16 .x5 _ (by decide)
    intro writes _
    let u := prepared base 17 (Libp2p.VarintLength.RISCV64.applyPeerWrites a16 writes)
    exact execute_add u (r 5) (r 10) (r 5) _ _ _
      ((fun (u : Machine) (regs : u.regs = (prepared base 17 a16).regs) => reg5 u (d.subscriptionTable) (by rw [regs, prepared_register _ _ _ _ (by decide)]; exact reg5_16)) u (prepared_regs_peers base 17 a16 writes))
      ((fun (u : Machine) (regs : u.regs = (prepared base 17 a16).regs) => reg10 u (state) (by rw [regs, prepared_register _ _ _ _ (by decide)]; exact reg10_16)) u (prepared_regs_peers base 17 a16 writes)) (put5 u _)
  have reg10_17 : a17.regs.get? .x10 = some (state) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans reg10_16
  have reg11_17 : a17.regs.get? .x11 = some (query) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans reg11_16
  have reg6_17 : a17.regs.get? .x6 = some ((((d.peer) * (d.topicCount)) + (d.topic)) <<< 6) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans reg6_16
  have reg5_17 : a17.regs.get? .x5 = some ((d.subscriptionTable) + (state)) := read_written_same _ _ _ _ _ (by decide)
  let a18 := writeAdvanced base 18 a17 .x6 (((((d.peer) * (d.topicCount)) + (d.topic)) <<< 6) + ((d.subscriptionTable) + (state)))
  have stable18 : Stable p s a18 := stable_written _ rfl stable17
  have pc18 : a18.regs.get? .PC = some (sitePC base 19) := by
    refine (written_pc base 18 a17 .x6 (((((d.peer) * (d.topicCount)) + (d.topic)) <<< 6) + ((d.subscriptionTable) + (state)))).trans (congrArg some ?_)
    change base + 62#64 + 2#64 = base + 64#64
    simp [BitVec.add_assoc]
  have step18 : Prefix p base stop state query output data a17 [projected base d 18] a18 := by
    change Prefix p base stop state query output data a17 [siteObservation base 18 a17] a18
    apply write_prefix entry stable17 (Stable.codeImage (show a17.mem = _ from same) entry.image) 18 pc17 .x6 _ (by decide)
    intro writes _
    let u := prepared base 18 (Libp2p.VarintLength.RISCV64.applyPeerWrites a17 writes)
    exact execute_add u (r 6) (r 5) (r 6) _ _ _
      ((fun (u : Machine) (regs : u.regs = (prepared base 18 a17).regs) => reg6 u ((((d.peer) * (d.topicCount)) + (d.topic)) <<< 6) (by rw [regs, prepared_register _ _ _ _ (by decide)]; exact reg6_17)) u (prepared_regs_peers base 18 a17 writes))
      ((fun (u : Machine) (regs : u.regs = (prepared base 18 a17).regs) => reg5 u ((d.subscriptionTable) + (state)) (by rw [regs, prepared_register _ _ _ _ (by decide)]; exact reg5_17)) u (prepared_regs_peers base 18 a17 writes)) (put6 u _)
  have reg10_18 : a18.regs.get? .x10 = some (state) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans reg10_17
  have reg11_18 : a18.regs.get? .x11 = some (query) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans reg11_17
  have reg5_18 : a18.regs.get? .x5 = some ((d.subscriptionTable) + (state)) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans reg5_17
  have reg6_18 : a18.regs.get? .x6 = some (((((d.peer) * (d.topicCount)) + (d.topic)) <<< 6) + ((d.subscriptionTable) + (state))) := read_written_same _ _ _ _ _ (by decide)
  let a19 := writeAdvanced base 19 a18 .x6 (d.subscription)
  have stable19 : Stable p s a19 := stable_written _ rfl stable18
  have pc19 : a19.regs.get? .PC = some (sitePC base 20) := by
    refine (written_pc base 19 a18 .x6 (d.subscription)).trans (congrArg some ?_)
    change base + 64#64 + 4#64 = base + 68#64
    simp [BitVec.add_assoc]
  have address19 : (((((d.peer) * (d.topicCount)) + (d.topic)) <<< 6) + ((d.subscriptionTable) + (state))) + 0#64 = d.subscriptionAddress := by rw [subscription_scalar, BitVec.shiftLeft_eq_mul_twoPow, entry.stateMatches]; simp only [BitVec.add_zero]; bv_omega
  have loan19 : Borrowed state query data (d.subscriptionAddress) 8 := Borrowed.subscription enabled supported
  have step19 := field_prefix entry stable18 (Stable.codeImage (show a18.mem = _ from same) entry.image) 19 pc18
    (r 6) (r 6) 0 rfl address19 loan19 (loanAligned entry loan19)
    (fun (u : Machine) (regs : u.regs = (prepared base 19 a18).regs) => reg6 u (((((d.peer) * (d.topicCount)) + (d.topic)) <<< 6) + ((d.subscriptionTable) + (state))) (by rw [regs, prepared_register _ _ _ _ (by decide)]; exact reg6_18)) .x6 rfl (by decide) put6
  have value19 : mappedBytes (p.view a18) (d.subscriptionAddress) 8 = d.subscription := by
    rw [snapshotAt entry (show a18.mem = _ from same), ← address19]
    rw [address19]
    simp [d, Input.enabled, Input.peer, Input.peerTable, Input.capability, Input.topicCount,
      Input.topic, Input.subscriptionTable, Input.subscription, offset, peerQueryOffset, entry.stateMatches, entry.queryMatches]
  rw [value19] at step19
  have event19 : siteObservation base 19 a18 = projected base d 19 := by
    change event base 19 ((a18.regs.get? .x6).map (fun a => (a + 0#64, 8))) = _
    rw [reg6_18]
    simp only [Option.map_some, address19]
    simp [projected, d, entry.stateMatches, entry.queryMatches]
  rw [event19] at step19
  have reg10_19 : a19.regs.get? .x10 = some (state) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans reg10_18
  have reg11_19 : a19.regs.get? .x11 = some (query) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans reg11_18
  have reg5_19 : a19.regs.get? .x5 = some ((d.subscriptionTable) + (state)) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans reg5_18
  have reg6_19 : a19.regs.get? .x6 = some (d.subscription) := read_written_same _ _ _ _ _ (by decide)
  let a20 := writeAdvanced base 20 a19 .x6 ((d.subscription) >>> 3)
  have stable20 : Stable p s a20 := stable_written _ rfl stable19
  have pc20 : a20.regs.get? .PC = some (sitePC base 21) := by
    refine (written_pc base 20 a19 .x6 ((d.subscription) >>> 3)).trans (congrArg some ?_)
    change base + 68#64 + 4#64 = base + 72#64
    simp [BitVec.add_assoc]
  have step20 : Prefix p base stop state query output data a19 [projected base d 20] a20 := by
    change Prefix p base stop state query output data a19 [siteObservation base 20 a19] a20
    apply write_prefix entry stable19 (Stable.codeImage (show a19.mem = _ from same) entry.image) 20 pc19 .x6 _ (by decide)
    intro writes _
    let u := prepared base 20 (Libp2p.VarintLength.RISCV64.applyPeerWrites a19 writes)
    have source := (fun (u : Machine) (regs : u.regs = (prepared base 20 a19).regs) => reg6 u (d.subscription) (by rw [regs, prepared_register _ _ _ _ (by decide)]; exact reg6_19)) u (prepared_regs_peers base 20 a19 writes)
    exact shift_right u (r 6) (r 6) 3 _ source _ (put6 u _)
  have reg10_20 : a20.regs.get? .x10 = some (state) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans reg10_19
  have reg11_20 : a20.regs.get? .x11 = some (query) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans reg11_19
  have reg5_20 : a20.regs.get? .x5 = some ((d.subscriptionTable) + (state)) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans reg5_19
  have reg6_20 : a20.regs.get? .x6 = some ((d.subscription) >>> 3) := read_written_same _ _ _ _ _ (by decide)
  let a21 := writeAdvanced base 21 a20 .x6 (((d.subscription) >>> 3) &&& 3#64)
  have stable21 : Stable p s a21 := stable_written _ rfl stable20
  have pc21 : a21.regs.get? .PC = some (sitePC base 22) := by
    refine (written_pc base 21 a20 .x6 (((d.subscription) >>> 3) &&& 3#64)).trans (congrArg some ?_)
    change base + 72#64 + 4#64 = base + 76#64
    simp [BitVec.add_assoc]
  have step21 : Prefix p base stop state query output data a20 [projected base d 21] a21 := by
    change Prefix p base stop state query output data a20 [siteObservation base 21 a20] a21
    apply write_prefix entry stable20 (Stable.codeImage (show a20.mem = _ from same) entry.image) 21 pc20 .x6 _ (by decide)
    intro writes _
    let u := prepared base 21 (Libp2p.VarintLength.RISCV64.applyPeerWrites a20 writes)
    have source := (fun (u : Machine) (regs : u.regs = (prepared base 21 a20).regs) => reg6 u ((d.subscription) >>> 3) (by rw [regs, prepared_register _ _ _ _ (by decide)]; exact reg6_20)) u (prepared_regs_peers base 21 a20 writes)
    exact execute_andi u _ (r 6) (r 6) 3 _ source (put6 u _)
  have reg10_21 : a21.regs.get? .x10 = some (state) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans reg10_20
  have reg11_21 : a21.regs.get? .x11 = some (query) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans reg11_20
  have reg5_21 : a21.regs.get? .x5 = some ((d.subscriptionTable) + (state)) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans reg5_20
  have reg6_21 : a21.regs.get? .x6 = some (((d.subscription) >>> 3) &&& 3#64) := read_written_same _ _ _ _ _ (by decide)
  have jump := jump_prefix entry stable21 (Stable.codeImage (show a21.mem = _ from same) entry.image)
    22 pc21 4 rfl (dest := sitePC base 24)
    (by change base + 76#64 + 4#64 = base + 80#64; bv_omega)
    (aligned_offset base entry.even 80 (by decide))
  have step22 : Prefix p base stop state query output data a21 [projected base d 22]
      (jumpAdvanced base 22 a21 (sitePC base 24)) := jump
  have result : d.result = (d.subscription >>> (3 : Nat)) &&& 3#64 := by
    unfold Input.result value
    rw [if_pos ⟨enabled, supported⟩, subscription_mask]
  have resultReg : (jumpAdvanced base 22 a21 (sitePC base 24)).regs.get? .x6 = some d.result := by
    rw [jump_register _ _ _ _ _ (by decide) (by decide), result]
    exact reg6_21
  obtain ⟨final, rest, frame, status, mem⟩ := from_store entry (stable_jump stable21) same
    (jump_pc _ _ _ _) resultReg
  exact ⟨final, step11 _ _ (step12 _ _ (step13 _ _ (step14 _ _ (step15 _ _ (step16 _ _ (step17 _ _ (step18 _ _ (step19 _ _ (step20 _ _ (step21 _ _ (step22 _ _ (rest)))))))))))), frame, status, mem⟩
private theorem from_enabled {p : Placement} {s t : Machine} {base state query output stop : Address}
    {data : CallData} (entry : Boundary p s base state query output stop data)
    (stableStart : Stable p s t) (same : t.mem = s.mem)
    (pcStart : t.regs.get? .PC = some (sitePC base 2))
    (knownState : t.regs.get? .x10 = some state) (enabled : data.snapshot.enabled ≠ 0#64)
    :
    Complete p base state query output stop data s t ((path data.snapshot).drop 2 |>.map (projected base data.snapshot)) data.snapshot.result := by
  let d := data.snapshot
  have stateReg : t.regs.get? .x10 = some state := knownState
  have queryReg : t.regs.get? .x11 = some query := (stableStart.registers .x11 rfl).trans entry.queryPointer
  let a2 := writeAdvanced base 2 t .x6 (d.peer)
  have stable2 : Stable p s a2 := stable_written _ rfl stableStart
  have pc2 : a2.regs.get? .PC = some (sitePC base 3) := by
    refine (written_pc base 2 t .x6 (d.peer)).trans (congrArg some ?_)
    change base + 8#64 + 4#64 = base + 12#64
    simp [BitVec.add_assoc]
  have address2 : (query) + 0#64 = query := by exact BitVec.add_zero _
  have loan2 : Borrowed state query data (query) 8 := Borrowed.peer enabled
  have step2 := field_prefix entry stableStart (Stable.codeImage (show t.mem = _ from same) entry.image) 2 pcStart
    (r 6) (r 11) 0 rfl address2 loan2 (loanAligned entry loan2)
    (fun (u : Machine) (regs : u.regs = (prepared base 2 t).regs) => reg11 u (query) (by rw [regs, prepared_register _ _ _ _ (by decide)]; exact queryReg)) .x6 rfl (by decide) put6
  have value2 : mappedBytes (p.view t) (query) 8 = d.peer := by
    rw [snapshotAt entry (show t.mem = _ from same), ← address2]
    rw [address2]
    simp [d, Input.enabled, Input.peer, Input.peerTable, Input.capability, Input.topicCount,
      Input.topic, Input.subscriptionTable, Input.subscription, offset, peerQueryOffset, entry.stateMatches, entry.queryMatches]
  rw [value2] at step2
  have event2 : siteObservation base 2 t = projected base d 2 := by
    change event base 2 ((t.regs.get? .x11).map (fun a => (a + 0#64, 8))) = _
    rw [queryReg]
    simp only [Option.map_some, address2]
    simp [projected, d, entry.stateMatches, entry.queryMatches]
  rw [event2] at step2
  have reg10_2 : a2.regs.get? .x10 = some (state) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans knownState
  have reg11_2 : a2.regs.get? .x11 = some (query) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans queryReg
  have reg6_2 : a2.regs.get? .x6 = some (d.peer) := read_written_same _ _ _ _ _ (by decide)
  let a3 := writeAdvanced base 3 a2 .x5 (d.peerTable)
  have stable3 : Stable p s a3 := stable_written _ rfl stable2
  have pc3 : a3.regs.get? .PC = some (sitePC base 4) := by
    refine (written_pc base 3 a2 .x5 (d.peerTable)).trans (congrArg some ?_)
    change base + 12#64 + 4#64 = base + 16#64
    simp [BitVec.add_assoc]
  have address3 : (state) + 1328#64 = (offset state statePeerTableOffset) := by rfl
  have loan3 : Borrowed state query data ((offset state statePeerTableOffset)) 8 := Borrowed.peerTable enabled
  have step3 := field_prefix entry stable2 (Stable.codeImage (show a2.mem = _ from same) entry.image) 3 pc2
    (r 5) (r 10) 1328 rfl address3 loan3 (loanAligned entry loan3)
    (fun (u : Machine) (regs : u.regs = (prepared base 3 a2).regs) => reg10 u (state) (by rw [regs, prepared_register _ _ _ _ (by decide)]; exact reg10_2)) .x5 rfl (by decide) put5
  have value3 : mappedBytes (p.view a2) ((offset state statePeerTableOffset)) 8 = d.peerTable := by
    rw [snapshotAt entry (show a2.mem = _ from same), ← address3]
    rw [address3]
    simp [d, Input.enabled, Input.peer, Input.peerTable, Input.capability, Input.topicCount,
      Input.topic, Input.subscriptionTable, Input.subscription, offset, peerQueryOffset, entry.stateMatches, entry.queryMatches]
  rw [value3] at step3
  have event3 : siteObservation base 3 a2 = projected base d 3 := by
    change event base 3 ((a2.regs.get? .x10).map (fun a => (a + 1328#64, 8))) = _
    rw [reg10_2]
    simp only [Option.map_some, address3]
    simp [projected, d, entry.stateMatches, entry.queryMatches]
  rw [event3] at step3
  have reg10_3 : a3.regs.get? .x10 = some (state) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans reg10_2
  have reg11_3 : a3.regs.get? .x11 = some (query) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans reg11_2
  have reg6_3 : a3.regs.get? .x6 = some (d.peer) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans reg6_2
  have reg5_3 : a3.regs.get? .x5 = some (d.peerTable) := read_written_same _ _ _ _ _ (by decide)
  let a4 := writeAdvanced base 4 a3 .x5 ((d.peerTable) + (state))
  have stable4 : Stable p s a4 := stable_written _ rfl stable3
  have pc4 : a4.regs.get? .PC = some (sitePC base 5) := by
    refine (written_pc base 4 a3 .x5 ((d.peerTable) + (state))).trans (congrArg some ?_)
    change base + 16#64 + 2#64 = base + 18#64
    simp [BitVec.add_assoc]
  have step4 : Prefix p base stop state query output data a3 [projected base d 4] a4 := by
    change Prefix p base stop state query output data a3 [siteObservation base 4 a3] a4
    apply write_prefix entry stable3 (Stable.codeImage (show a3.mem = _ from same) entry.image) 4 pc3 .x5 _ (by decide)
    intro writes _
    let u := prepared base 4 (Libp2p.VarintLength.RISCV64.applyPeerWrites a3 writes)
    exact execute_add u (r 5) (r 10) (r 5) _ _ _
      ((fun (u : Machine) (regs : u.regs = (prepared base 4 a3).regs) => reg5 u (d.peerTable) (by rw [regs, prepared_register _ _ _ _ (by decide)]; exact reg5_3)) u (prepared_regs_peers base 4 a3 writes))
      ((fun (u : Machine) (regs : u.regs = (prepared base 4 a3).regs) => reg10 u (state) (by rw [regs, prepared_register _ _ _ _ (by decide)]; exact reg10_3)) u (prepared_regs_peers base 4 a3 writes)) (put5 u _)
  have reg10_4 : a4.regs.get? .x10 = some (state) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans reg10_3
  have reg11_4 : a4.regs.get? .x11 = some (query) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans reg11_3
  have reg6_4 : a4.regs.get? .x6 = some (d.peer) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans reg6_3
  have reg5_4 : a4.regs.get? .x5 = some ((d.peerTable) + (state)) := read_written_same _ _ _ _ _ (by decide)
  let a5 := writeAdvanced base 5 a4 .x7 (184#64)
  have stable5 : Stable p s a5 := stable_written _ rfl stable4
  have pc5 : a5.regs.get? .PC = some (sitePC base 6) := by
    refine (written_pc base 5 a4 .x7 (184#64)).trans (congrArg some ?_)
    change base + 18#64 + 4#64 = base + 22#64
    simp [BitVec.add_assoc]
  have step5 : Prefix p base stop state query output data a4 [projected base d 5] a5 := by
    change Prefix p base stop state query output data a4 [siteObservation base 5 a4] a5
    exact constant_prefix entry stable4 (Stable.codeImage (show a4.mem = _ from same) entry.image) 5 pc4 (r 7) .x7 (by decide) rfl 184 rfl put7
  have reg10_5 : a5.regs.get? .x10 = some (state) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans reg10_4
  have reg11_5 : a5.regs.get? .x11 = some (query) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans reg11_4
  have reg6_5 : a5.regs.get? .x6 = some (d.peer) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans reg6_4
  have reg5_5 : a5.regs.get? .x5 = some ((d.peerTable) + (state)) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans reg5_4
  have reg7_5 : a5.regs.get? .x7 = some (184#64) := read_written_same _ _ _ _ _ (by decide)
  let a6 := writeAdvanced base 6 a5 .x7 ((d.peer) * (184#64))
  have stable6 : Stable p s a6 := stable_written _ rfl stable5
  have pc6 : a6.regs.get? .PC = some (sitePC base 7) := by
    refine (written_pc base 6 a5 .x7 ((d.peer) * (184#64))).trans (congrArg some ?_)
    change base + 22#64 + 4#64 = base + 26#64
    simp [BitVec.add_assoc]
  have step6 : Prefix p base stop state query output data a5 [projected base d 6] a6 := by
    change Prefix p base stop state query output data a5 [siteObservation base 6 a5] a6
    apply write_prefix entry stable5 (Stable.codeImage (show a5.mem = _ from same) entry.image) 6 pc5 .x7 _ (by decide)
    intro writes _
    let u := prepared base 6 (Libp2p.VarintLength.RISCV64.applyPeerWrites a5 writes)
    exact execute_multiply u (r 6) (r 7) (r 7) _ _ _
      ((fun (u : Machine) (regs : u.regs = (prepared base 6 a5).regs) => reg6 u (d.peer) (by rw [regs, prepared_register _ _ _ _ (by decide)]; exact reg6_5)) u (prepared_regs_peers base 6 a5 writes))
      ((fun (u : Machine) (regs : u.regs = (prepared base 6 a5).regs) => reg7 u (184#64) (by rw [regs, prepared_register _ _ _ _ (by decide)]; exact reg7_5)) u (prepared_regs_peers base 6 a5 writes)) (put7 u _)
  have reg10_6 : a6.regs.get? .x10 = some (state) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans reg10_5
  have reg11_6 : a6.regs.get? .x11 = some (query) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans reg11_5
  have reg6_6 : a6.regs.get? .x6 = some (d.peer) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans reg6_5
  have reg5_6 : a6.regs.get? .x5 = some ((d.peerTable) + (state)) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans reg5_5
  have reg7_6 : a6.regs.get? .x7 = some ((d.peer) * (184#64)) := read_written_same _ _ _ _ _ (by decide)
  let a7 := writeAdvanced base 7 a6 .x5 (((d.peerTable) + (state)) + ((d.peer) * (184#64)))
  have stable7 : Stable p s a7 := stable_written _ rfl stable6
  have pc7 : a7.regs.get? .PC = some (sitePC base 8) := by
    refine (written_pc base 7 a6 .x5 (((d.peerTable) + (state)) + ((d.peer) * (184#64)))).trans (congrArg some ?_)
    change base + 26#64 + 2#64 = base + 28#64
    simp [BitVec.add_assoc]
  have step7 : Prefix p base stop state query output data a6 [projected base d 7] a7 := by
    change Prefix p base stop state query output data a6 [siteObservation base 7 a6] a7
    apply write_prefix entry stable6 (Stable.codeImage (show a6.mem = _ from same) entry.image) 7 pc6 .x5 _ (by decide)
    intro writes _
    let u := prepared base 7 (Libp2p.VarintLength.RISCV64.applyPeerWrites a6 writes)
    exact execute_add u (r 5) (r 7) (r 5) _ _ _
      ((fun (u : Machine) (regs : u.regs = (prepared base 7 a6).regs) => reg5 u ((d.peerTable) + (state)) (by rw [regs, prepared_register _ _ _ _ (by decide)]; exact reg5_6)) u (prepared_regs_peers base 7 a6 writes))
      ((fun (u : Machine) (regs : u.regs = (prepared base 7 a6).regs) => reg7 u ((d.peer) * (184#64)) (by rw [regs, prepared_register _ _ _ _ (by decide)]; exact reg7_6)) u (prepared_regs_peers base 7 a6 writes)) (put5 u _)
  have reg10_7 : a7.regs.get? .x10 = some (state) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans reg10_6
  have reg11_7 : a7.regs.get? .x11 = some (query) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans reg11_6
  have reg6_7 : a7.regs.get? .x6 = some (d.peer) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans reg6_6
  have reg7_7 : a7.regs.get? .x7 = some ((d.peer) * (184#64)) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans reg7_6
  have reg5_7 : a7.regs.get? .x5 = some (((d.peerTable) + (state)) + ((d.peer) * (184#64))) := read_written_same _ _ _ _ _ (by decide)
  let a8 := writeAdvanced base 8 a7 .x5 (d.capability)
  have stable8 : Stable p s a8 := stable_written _ rfl stable7
  have pc8 : a8.regs.get? .PC = some (sitePC base 9) := by
    refine (written_pc base 8 a7 .x5 (d.capability)).trans (congrArg some ?_)
    change base + 28#64 + 4#64 = base + 32#64
    simp [BitVec.add_assoc]
  have address8 : (((d.peerTable) + (state)) + ((d.peer) * (184#64))) + 72#64 = d.capabilityAddress := by rw [capability_scalar, entry.stateMatches]; bv_omega
  have loan8 : Borrowed state query data (d.capabilityAddress) 8 := Borrowed.capability enabled
  have step8 := field_prefix entry stable7 (Stable.codeImage (show a7.mem = _ from same) entry.image) 8 pc7
    (r 5) (r 5) 72 rfl address8 loan8 (loanAligned entry loan8)
    (fun (u : Machine) (regs : u.regs = (prepared base 8 a7).regs) => reg5 u (((d.peerTable) + (state)) + ((d.peer) * (184#64))) (by rw [regs, prepared_register _ _ _ _ (by decide)]; exact reg5_7)) .x5 rfl (by decide) put5
  have value8 : mappedBytes (p.view a7) (d.capabilityAddress) 8 = d.capability := by
    rw [snapshotAt entry (show a7.mem = _ from same), ← address8]
    rw [address8]
    simp [d, Input.enabled, Input.peer, Input.peerTable, Input.capability, Input.topicCount,
      Input.topic, Input.subscriptionTable, Input.subscription, offset, peerQueryOffset, entry.stateMatches, entry.queryMatches]
  rw [value8] at step8
  have event8 : siteObservation base 8 a7 = projected base d 8 := by
    change event base 8 ((a7.regs.get? .x5).map (fun a => (a + 72#64, 8))) = _
    rw [reg5_7]
    simp only [Option.map_some, address8]
    simp [projected, d, entry.stateMatches, entry.queryMatches]
  rw [event8] at step8
  have reg10_8 : a8.regs.get? .x10 = some (state) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans reg10_7
  have reg11_8 : a8.regs.get? .x11 = some (query) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans reg11_7
  have reg6_8 : a8.regs.get? .x6 = some (d.peer) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans reg6_7
  have reg7_8 : a8.regs.get? .x7 = some ((d.peer) * (184#64)) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans reg7_7
  have reg5_8 : a8.regs.get? .x5 = some (d.capability) := read_written_same _ _ _ _ _ (by decide)
  let a9 := writeAdvanced base 9 a8 .x5 ((d.capability) &&& 64#64)
  have stable9 : Stable p s a9 := stable_written _ rfl stable8
  have pc9 : a9.regs.get? .PC = some (sitePC base 10) := by
    refine (written_pc base 9 a8 .x5 ((d.capability) &&& 64#64)).trans (congrArg some ?_)
    change base + 32#64 + 4#64 = base + 36#64
    simp [BitVec.add_assoc]
  have step9 : Prefix p base stop state query output data a8 [projected base d 9] a9 := by
    change Prefix p base stop state query output data a8 [siteObservation base 9 a8] a9
    apply write_prefix entry stable8 (Stable.codeImage (show a8.mem = _ from same) entry.image) 9 pc8 .x5 _ (by decide)
    intro writes _
    let u := prepared base 9 (Libp2p.VarintLength.RISCV64.applyPeerWrites a8 writes)
    have source := (fun (u : Machine) (regs : u.regs = (prepared base 9 a8).regs) => reg5 u (d.capability) (by rw [regs, prepared_register _ _ _ _ (by decide)]; exact reg5_8)) u (prepared_regs_peers base 9 a8 writes)
    exact execute_andi u _ (r 5) (r 5) 64 _ source (put5 u _)
  have reg10_9 : a9.regs.get? .x10 = some (state) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans reg10_8
  have reg11_9 : a9.regs.get? .x11 = some (query) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans reg11_8
  have reg6_9 : a9.regs.get? .x6 = some (d.peer) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans reg6_8
  have reg7_9 : a9.regs.get? .x7 = some ((d.peer) * (184#64)) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans reg7_8
  have reg5_9 : a9.regs.get? .x5 = some ((d.capability) &&& 64#64) := read_written_same _ _ _ _ _ (by decide)
  have branch10 := branch_prefix entry stable9 (Stable.codeImage (show a9.mem = _ from same) entry.image)
    10 pc9 (r 5) (r 0) ((d.capability) &&& 64#64) 0 true 42 rfl
    (fun (u : Machine) (regs : u.regs = (prepared base 10 a9).regs) => reg5 u ((d.capability) &&& 64#64) (by rw [regs, prepared_register _ _ _ _ (by decide)]; exact reg5_9)) (fun u _ => read_x0 u)
    (target := sitePC base 23) (by change base + 36#64 + 42#64 = base + 78#64; simp [BitVec.add_assoc])
    (aligned_offset base entry.even 78 (by decide))
  have event10 : siteObservation base 10 a9 = projected base d 10 := rfl
  rw [event10] at branch10
  by_cases hit : negotiated d.capability = true
  · have mask : d.capability &&& 64#64 ≠ 0#64 := by
      intro h
      have impossible := (negotiated_mask d.capability).mpr h
      simp [hit] at impossible
    simp only [show ((d.capability &&& 64#64) == (0 : Address)) = false from beq_eq_false_iff_ne.mpr mask, show (false == true) = false from rfl, Bool.false_eq_true, if_false] at branch10
    have nextPC : (fallthrough base 10 a9).regs.get? .PC = some (sitePC base 11) := by
      simpa [sequentialTarget, sitePC, siteAt, sites, BitVec.add_assoc] using fall_pc base 10 a9
    have stateLive := (fall_register base 10 a9 .x10 (by decide) (by decide)).trans reg10_9
    have peerLive := (fall_register base 10 a9 .x6 (by decide) (by decide)).trans reg6_9
    obtain ⟨final, rest, frame, status, mem⟩ := from_supported entry (stable_fallthrough stable9)
      same nextPC stateLive peerLive enabled hit
    have step10 : Prefix p base stop state query output data a9 [projected base d 10]
        (fallthrough base 10 a9) := branch10
    have traceEq : (path data.snapshot).drop 2 = [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
        14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26] := by
      rw [path, if_neg enabled, if_pos hit]
      rfl
    rw [traceEq]
    exact ⟨final, step2 _ _ (step3 _ _ (step4 _ _ (step5 _ _ (step6 _ _ (step7 _ _ (step8 _ _ (step9 _ _ (step10 _ _ (rest))))))))), frame, status, mem⟩
  · have absent : negotiated d.capability = false := by cases h : negotiated d.capability <;> simp_all
    have mask := (negotiated_mask d.capability).mp absent
    simp only [mask, beq_self_eq_true, if_true] at branch10
    obtain ⟨final, rest, frame, status, mem⟩ := from_zero entry (stable_jump stable9) same
      (jump_pc base 10 a9 (sitePC base 23))
    have step10 : Prefix p base stop state query output data a9 [projected base d 10]
        (jumpAdvanced base 10 a9 (sitePC base 23)) := branch10
    have result : d.result = 0#64 := by simp [Input.result, value, absent]
    have traceEq : (path data.snapshot).drop 2 = [2, 3, 4, 5, 6, 7, 8, 9, 10, 23, 24, 25, 26] := by
      rw [path, if_neg enabled, if_neg hit]
      rfl
    rw [traceEq, show data.snapshot.result = 0#64 from result]
    exact ⟨final, step2 _ _ (step3 _ _ (step4 _ _ (step5 _ _ (step6 _ _ (step7 _ _ (step8 _ _ (step9 _ _ (step10 _ _ (rest))))))))), frame, status, mem⟩
theorem referenceExecution {p : Placement} {s : Machine} {base state query output stop : Address}
    {data : CallData} (entry : Boundary p s base state query output stop data) :
    Complete p base state query output stop data s s (publicTrace base data) data.snapshot.result := by
  let d := data.snapshot
  let t := s
  have stableStart := Stable.refl p s
  have same : t.mem = s.mem := rfl
  have pcStart : t.regs.get? .PC = some (sitePC base 0) := by
    simpa [sitePC, siteAt, sites] using entry.pc
  have knownState := entry.statePointer
  let a0 := writeAdvanced base 0 t .x5 (d.enabled)
  have stable0 : Stable p s a0 := stable_written _ rfl stableStart
  have pc0 : a0.regs.get? .PC = some (sitePC base 1) := by
    refine (written_pc base 0 t .x5 (d.enabled)).trans (congrArg some ?_)
    change base + 0#64 + 4#64 = base + 4#64
    simp [BitVec.add_assoc]
  have address0 : (state) + 1216#64 = (offset state stateConfigOffset) := by rfl
  have loan0 : Borrowed state query data ((offset state stateConfigOffset)) 8 := Borrowed.config
  have step0 := field_prefix entry stableStart (Stable.codeImage (show t.mem = _ from same) entry.image) 0 pcStart
    (r 5) (r 10) 1216 rfl address0 loan0 (loanAligned entry loan0)
    (fun (u : Machine) (regs : u.regs = (prepared base 0 t).regs) => reg10 u (state) (by rw [regs, prepared_register _ _ _ _ (by decide)]; exact knownState)) .x5 rfl (by decide) put5
  have value0 : mappedBytes (p.view t) ((offset state stateConfigOffset)) 8 = d.enabled := by
    rw [snapshotAt entry (show t.mem = _ from same), ← address0]
    rw [address0]
    simp [d, Input.enabled, Input.peer, Input.peerTable, Input.capability, Input.topicCount,
      Input.topic, Input.subscriptionTable, Input.subscription, offset, peerQueryOffset, entry.stateMatches, entry.queryMatches]
  rw [value0] at step0
  have event0 : siteObservation base 0 t = projected base d 0 := by
    change event base 0 ((t.regs.get? .x10).map (fun a => (a + 1216#64, 8))) = _
    rw [knownState]
    simp only [Option.map_some, address0]
    simp [projected, d, entry.stateMatches, entry.queryMatches]
  rw [event0] at step0
  have reg10_0 : a0.regs.get? .x10 = some (state) :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans knownState
  have reg5_0 : a0.regs.get? .x5 = some (d.enabled) := read_written_same _ _ _ _ _ (by decide)
  have branch1 := branch_prefix entry stable0 (Stable.codeImage (show a0.mem = _ from same) entry.image)
    1 pc0 (r 5) (r 0) (d.enabled) 0 true 74 rfl
    (fun (u : Machine) (regs : u.regs = (prepared base 1 a0).regs) => reg5 u (d.enabled) (by rw [regs, prepared_register _ _ _ _ (by decide)]; exact reg5_0)) (fun u _ => read_x0 u)
    (target := sitePC base 23) (by change base + 4#64 + 74#64 = base + 78#64; simp [BitVec.add_assoc])
    (aligned_offset base entry.even 78 (by decide))
  have event1 : siteObservation base 1 a0 = projected base d 1 := rfl
  rw [event1] at branch1
  by_cases off : d.enabled = 0#64
  · simp only [off, beq_self_eq_true, if_true] at branch1
    obtain ⟨final, rest, frame, status, mem⟩ := from_zero entry (stable_jump stable0) same
      (jump_pc base 1 a0 (sitePC base 23))
    have step1 : Prefix p base stop state query output data a0 [projected base d 1]
        (jumpAdvanced base 1 a0 (sitePC base 23)) := branch1
    have result : d.result = 0#64 := by simp [Input.result, value, off]
    have traceEq : path data.snapshot = [0, 1, 23, 24, 25, 26] := by
      rw [path, if_pos off]
    rw [publicTrace, traceEq, show data.snapshot.result = 0#64 from result]
    exact ⟨final, step0 _ _ (step1 _ _ rest), frame, status, mem⟩
  · have miss : ((d.enabled == 0#64) == true) ≠ true := by simp [off]
    simp only [show (d.enabled == (0 : Address)) = false from beq_eq_false_iff_ne.mpr off, show (false == true) = false from rfl, Bool.false_eq_true, if_false] at branch1
    have nextPC : (fallthrough base 1 a0).regs.get? .PC = some (sitePC base 2) := by
      simpa [sequentialTarget, sitePC, siteAt, sites, BitVec.add_assoc] using fall_pc base 1 a0
    have stateLive := (fall_register base 1 a0 .x10 (by decide) (by decide)).trans reg10_0
    obtain ⟨final, rest, frame, status, mem⟩ := from_enabled entry (stable_fallthrough stable0)
      same nextPC stateLive off
    have step1 : Prefix p base stop state query output data a0 [projected base d 1]
        (fallthrough base 1 a0) := branch1
    refine ⟨final, ?_, frame, status, mem⟩
    have run := step0 _ _ (step1 _ _ rest)
    have on : data.snapshot.enabled ≠ 0#64 := off
    by_cases hit : negotiated data.snapshot.capability = true
    · simp only [path, if_neg on, if_pos hit] at run
      simpa only [publicTrace, path, if_neg on, if_pos hit] using run
    · simp only [path, if_neg on, if_neg hit] at run
      simpa only [publicTrace, path, if_neg on, if_neg hit] using run

end Libp2p.PartialFlags.RISCV64
