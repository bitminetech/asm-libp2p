import Proofs.OnAppScoreARM64Prefix
import Proofs.OnAppScoreARM64Return

namespace Libp2p.OnAppScore.ARM64

open Arm64
open MplexHeader (Span Disjoint subspan)
open MplexHeader.ARM64.Memory (Agree)
open VarintLength.ARM64 (ambient read64_after_write64)

variable [placement : Placement] [peerPlacement : Peer.ARM64.Placement]

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

def finalState (base : Val) (s : State) (g : Peer.Geometry) : State :=
  let t := Peer.ARM64.finalState (leaf base) (ready base s) g
  finish s (afterUpdate base s g (afterLookup base s g t))

theorem serial {base s extent g} (e : Entry base s extent g) :
    Retires base (fullTrace base s g) s (finalState base s g) := by
  let t := Peer.ARM64.finalState (leaf base) (ready base s) g
  have proof := compose_peer e
  obtain ⟨path, memory, pc, sp, _, _, _⟩ := Peer.ARM64.serial proof
  have live : t.status = .Running := by
    have erased := congrArg State.status (Peer.ARM64.effectsExact proof).2
    exact erased.trans e.running
  have link : t.pc = site base 5 := pc.trans (ready_regs base s).2.2.2
  have spFrame : t.sp = frame s := sp
  have memoryExact : t.mem = peerMemory base s g := memory
  have out : t.mem.read64 (resultSlot s) = result s g := by
    rw [memoryExact]
    unfold peerMemory
    rw [← (ready_regs base s).2.2.1, Peer.ARM64.final_read]
    exact ready_result base s extent g e.stateStack e.inputStack e.valid
  exact (setup_steps e).append ((peer_steps path).append
    (return_steps e link spFrame live memoryExact out))

theorem final_memory {base s extent g} (e : Entry base s extent g) :
    (finalState base s g).mem = updated base s g := by
  unfold finalState finish afterUpdate updated
  split
  · exact (Peer.ARM64.serial (compose_peer e)).2.1
  · rfl

omit placement peerPlacement in
theorem result_is_offset {s : State} {g : Peer.Geometry} {extent : Nat}
    (valid : Peer.Valid extent g) :
    result s g = 0 ↔ Peer.lookup g (header s) (handle s) = 0 := by
  rw [result]
  have fits : Peer.lookup g (header s) (handle s) < 2^64 := by
    by_cases miss : Peer.lookup g (header s) (handle s) = 0
    · simp [miss]
    · let offset := Peer.lookup g (header s) (handle s) + fieldOffset
      have hit : update g (header s) ⟨handle s, bits s⟩ = some (offset, bits s) := by
        simp [update, offset, miss]
      have bound := (update_in_state valid (header s) ⟨handle s, bits s⟩ hit).2.1
      have large := valid.extentFits
      change Peer.lookup g (header s) (handle s) + fieldOffset + 8 ≤ extent at bound
      omega
  constructor
  · intro matchZero
    have p := congrArg BitVec.toNat matchZero
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits] using p
  · intro miss
    simp [miss]

theorem reference {base s extent g} (e : Entry base s extent g) :
    let final := finalState base s g
    final.readReg64 .x0 = 0 ∧
    match update g (header s) ⟨handle s, bits s⟩ with
    | none => Agree final.mem s.mem (node s) extent
    | some (off, value) =>
      let p := node s + BitVec.ofNat 64 off
      final.mem.read64 p = value ∧
        ∀ a, Span (node s) extent a → ¬ Span p 8 a → final.mem.cells a = s.mem.cells a := by
  have ret : (finalState base s g).readReg64 .x0 = 0 := rfl
  refine ⟨ret, ?_⟩
  rw [final_memory e]
  have eq := result_is_offset (s := s) e.valid
  by_cases miss : result s g = 0
  · have absent := eq.mp miss
    simp only [update, if_pos absent, updated, if_pos miss]
    exact peer_agree base s g e.stateStack
  · have present := fun h => miss (eq.mpr h)
    simp only [update, if_neg present, updated, if_neg miss]
    have p : node s + BitVec.ofNat 64 (Peer.lookup g (header s) (handle s) + fieldOffset) =
        scoreAddress s g := by
      unfold scoreAddress result fieldOffset
      rw [BitVec.ofNat_add, BitVec.add_assoc]
      rfl
    rw [p]
    exact ⟨read64_after_write64 _ _ _, fun a state region =>
      (MplexHeader.ARM64.Memory.write64_outside _ _ _ a region).trans
        (peer_agree base s g e.stateStack a state)⟩

end Libp2p.OnAppScore.ARM64
