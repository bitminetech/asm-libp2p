import Proofs.EventRoomRISCV64Serial

namespace Libp2p.EventRoom.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

private theorem keepState (base : Address) (i j yes no : Fin 39) (tag : Address)
    (take : Bool) (t : Machine) :
    (afterTest base i j yes no tag take t).regs.get? .x10 = t.regs.get? .x10 := by
  unfold afterTest
  cases take
  · rw [if_neg Bool.false_ne_true, readFall _ _ _ _ (by decide) (by decide)]
    exact readAdvancedOther _ _ _ _ _ _ (by decide) (by decide) (by decide)
  · rw [if_pos rfl, readJumped _ _ _ _ _ (by decide) (by decide)]
    exact readAdvancedOther _ _ _ _ _ _ (by decide) (by decide) (by decide)

private theorem finishFront {c : Call} {p : Placement} {s t u : Machine} {prelude suffix : List (Fin 39)}
    (front : Segment c p t (prelude.map (eventAt c)) u)
    (rest : finishContract c p s u suffix) : finishContract c p s t (prelude ++ suffix) := by
  obtain ⟨final, tail, stable, status, exit, memory⟩ := rest
  exact ⟨final, by simpa only [List.map_append, List.append_assoc] using front.trans tail,
    stable, status, exit, memory⟩

private theorem ordinaryValue (c : Call) (n : c.kind ≠ 24) (r : c.kind ≠ 4) (p : c.kind ≠ 21)
    (d : c.kind ≠ 6) (q : c.kind ≠ 3) (k : c.kind ≠ 8) : resultWord c = 1024 := by
  have different (i : Nat) (bound : i < 2^64) (ne : c.kind ≠ BitVec.ofNat 64 i) :
      c.fields.kind ≠ i := fun equal => ne ((kindNat _ _ bound).mp equal)
  have n' := different 24 (by decide) n
  have r' := different 4 (by decide) r
  have p' := different 21 (by decide) p
  have d' := different 6 (by decide) d
  have q' := different 3 (by decide) q
  have k' := different 8 (by decide) k
  unfold resultWord bytesNeeded
  split <;> first | contradiction | rfl

private theorem fixedValue (c : Call) (same : c.kind = 6 ∨ c.kind = 3 ∨ c.kind = 8) :
    resultWord c = 16384 := by
  rcases same with h | h | h <;> simp [resultWord, bytesNeeded, Call.fields, h]

theorem closed_refinement {c : Call} {p : Placement} {s : Machine}
    (b : Boundary c p s) (im : ImageMapped (p.view s) c.base) :
    ∃ final, ClosedExecution c.base c.stop (PeerSafe c p) s (callTrace c) final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧
      final.regs.get? .PC = some c.stop ∧ final.mem = (resultState c p s).mem := by
  have initial : Active c p s s 0 := ⟨Stable.refl p s, rfl,
    by simpa [sitePC, siteAt, sites] using b.initialPC⟩
  obtain ⟨entered, a1⟩ := readKind b im initial b.initialInput
  have kind1 : (writeAdvanced c.base 0 s .x13 c.kind).regs.get? .x13 = some c.kind := by carryReg
  have state1 : (writeAdvanced c.base 0 s .x13 c.kind).regs.get? .x10 = some c.state := by
    have state := b.initialState
    carryReg
  suffices composite : ∃ final, Segment c p s (callTrace c) final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧
      final.regs.get? .PC = some c.stop ∧ final.mem = (resultState c p s).mem by
    obtain ⟨final, segment, stable, status, exit, memory⟩ := composite
    exact ⟨final, segment.close exit, stable, status, exit, memory⟩
  by_cases tag24 : c.kind = 24#64
  · obtain ⟨take24, a3, kind3⟩ := testKind b im 1 2 15 3 a1
      24 24 rfl rfl (by decide) 38 false rfl (by decide) (by decide) (by decide)
      (fun _ => rfl) (fun _ => rfl) kind1 false (by simp [takeBranch, tag24])
    have state3 : (afterTest c.base 1 2 15 3 24 false _).regs.get? .x10 = some c.state :=
      (keepState c.base 1 2 15 3 24 false _).trans state1
    have tail := datagram b a3 im tag24 state3
    have whole := finishFront (prelude := [0, 1, 2]) (entered.trans take24) tail
    simpa [finishContract, callTrace, callSites, tag24] using whole
  obtain ⟨passed24, a15, kind15⟩ := testKind b im 1 2 15 3 a1
    24 24 rfl rfl (by decide) 38 false rfl (by decide) (by decide) (by decide)
    (fun _ => rfl) (fun _ => rfl) kind1 true (by simp [takeBranch, tag24])
  have state15 : (afterTest c.base 1 2 15 3 24 true _).regs.get? .x10 = some c.state :=
    (keepState c.base 1 2 15 3 24 true _).trans state1
  by_cases tag4 : c.kind = 4#64
  · obtain ⟨take4, a17, kind17⟩ := testKind b im 15 16 21 17 a15
      4 4 rfl rfl (by decide) 16 false rfl (by decide) (by decide) (by decide)
      (fun _ => rfl) (fun _ => rfl) kind15 false (by simp [takeBranch, tag4])
    have tail := scaledReceived b a17 im tag4
    have whole := finishFront (prelude := [0, 1, 2, 15, 16]) (entered.trans passed24 |>.trans take4) tail
    simpa [finishContract, callTrace, callSites, tag24, tag4] using whole
  obtain ⟨passed4, a21, kind21⟩ := testKind b im 15 16 21 17 a15
    4 4 rfl rfl (by decide) 16 false rfl (by decide) (by decide) (by decide)
    (fun _ => rfl) (fun _ => rfl) kind15 true (by simp [takeBranch, tag4])
  have state21 : (afterTest c.base 15 16 21 17 4 true _).regs.get? .x10 = some c.state :=
    (keepState c.base 15 16 21 17 4 true _).trans state15
  by_cases tag21 : c.kind = 21#64
  · obtain ⟨take21, a23, kind23⟩ := testKind b im 21 22 27 23 a21
      21 21 rfl rfl (by decide) 16 false rfl (by decide) (by decide) (by decide)
      (fun _ => rfl) (fun _ => rfl) kind21 false (by simp [takeBranch, tag21])
    have state23 : (afterTest c.base 21 22 27 23 21 false _).regs.get? .x10 = some c.state :=
      (keepState c.base 21 22 27 23 21 false _).trans state21
    have tail := scaledPeers b a23 im tag21 state23
    have whole := finishFront (prelude := [0, 1, 2, 15, 16, 21, 22]) (entered.trans passed24 |>.trans passed4 |>.trans take21) tail
    simpa [finishContract, callTrace, callSites, tag24, tag4, tag21] using whole
  obtain ⟨passed21, a27, kind27⟩ := testKind b im 21 22 27 23 a21
    21 21 rfl rfl (by decide) 16 false rfl (by decide) (by decide) (by decide)
    (fun _ => rfl) (fun _ => rfl) kind21 true (by simp [takeBranch, tag21])
  by_cases tag6 : c.kind = 6#64
  · obtain ⟨take6, a35, kind35⟩ := testKind b im 27 28 35 29 a27
      6 6 rfl rfl (by decide) 22 true rfl (by decide) (by decide) (by decide)
      (fun _ => rfl) (fun _ => rfl) kind27 true (by simp [takeBranch, tag6])
    have tail := fixed b a35 im (fixedValue c (.inl tag6))
    have whole := finishFront (prelude := [0, 1, 2, 15, 16, 21, 22, 27, 28]) (entered.trans passed24 |>.trans passed4 |>.trans passed21 |>.trans take6) tail
    simpa [finishContract, callTrace, callSites, tag24, tag4, tag21, tag6] using whole
  obtain ⟨passed6, a29, kind29⟩ := testKind b im 27 28 35 29 a27
    6 6 rfl rfl (by decide) 22 true rfl (by decide) (by decide) (by decide)
    (fun _ => rfl) (fun _ => rfl) kind27 false (by simp [takeBranch, tag6])
  by_cases tag3 : c.kind = 3#64
  · obtain ⟨take3, a35, kind35⟩ := testKind b im 29 30 35 31 a29
      3 3 rfl rfl (by decide) 16 true rfl (by decide) (by decide) (by decide)
      (fun _ => rfl) (fun _ => rfl) kind29 true (by simp [takeBranch, tag3])
    have tail := fixed b a35 im (fixedValue c (.inr (.inl tag3)))
    have whole := finishFront (prelude := [0, 1, 2, 15, 16, 21, 22, 27, 28, 29, 30]) (entered.trans passed24 |>.trans passed4 |>.trans passed21 |>.trans passed6 |>.trans take3) tail
    simpa [finishContract, callTrace, callSites, tag24, tag4, tag21, tag6, tag3] using whole
  obtain ⟨passed3, a31, kind31⟩ := testKind b im 29 30 35 31 a29
    3 3 rfl rfl (by decide) 16 true rfl (by decide) (by decide) (by decide)
    (fun _ => rfl) (fun _ => rfl) kind29 false (by simp [takeBranch, tag3])
  by_cases tag8 : c.kind = 8#64
  · obtain ⟨take8, a35, kind35⟩ := testKind b im 31 32 35 33 a31
      8 8 rfl rfl (by decide) 10 true rfl (by decide) (by decide) (by decide)
      (fun _ => rfl) (fun _ => rfl) kind31 true (by simp [takeBranch, tag8])
    have tail := fixed b a35 im (fixedValue c (.inr (.inr tag8)))
    have whole := finishFront (prelude := [0, 1, 2, 15, 16, 21, 22, 27, 28, 29, 30, 31, 32]) (entered.trans passed24 |>.trans passed4 |>.trans passed21 |>.trans passed6 |>.trans passed3 |>.trans take8) tail
    simpa [finishContract, callTrace, callSites, tag24, tag4, tag21, tag6, tag3, tag8] using whole
  obtain ⟨passed8, a33, kind33⟩ := testKind b im 31 32 35 33 a31
    8 8 rfl rfl (by decide) 10 true rfl (by decide) (by decide) (by decide)
    (fun _ => rfl) (fun _ => rfl) kind31 false (by simp [takeBranch, tag8])
  have tail := defaultCase b a33 im (ordinaryValue c tag24 tag4 tag21 tag6 tag3 tag8)
  have whole := finishFront (prelude := [0, 1, 2, 15, 16, 21, 22, 27, 28, 29, 30, 31, 32]) (entered.trans passed24 |>.trans passed4 |>.trans passed21
    |>.trans passed6 |>.trans passed3 |>.trans passed8) tail
  simpa [finishContract, callTrace, callSites, tag24, tag4, tag21, tag6, tag3, tag8] using whole

end Libp2p.EventRoom.RISCV64
