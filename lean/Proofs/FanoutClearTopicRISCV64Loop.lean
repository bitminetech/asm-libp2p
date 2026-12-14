import Proofs.FanoutClearTopicRISCV64Control
import Proofs.DecayRISCV64Retire

noncomputable section
namespace Libp2p.FanoutClearTopic.RISCV64

open VarintLength.RISCV64 (applyPeerWrites)
open QEvent.RISCV64 (applyPeerWrites_regs put_peers)

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation)
open Decay.RISCV64 (branchTaken)
open VarintLength.RISCV64 (aligned_offset region_contains_offset)

set_option maxRecDepth 15000
set_option maxHeartbeats 1900000

structure Header (c : Call) (p : Mapping) (s t : Machine) (n : Nat) : Prop where
  stable : Stable p s t
  loaded : Loaded c p t
  pc : t.regs.get? .PC = some (sitePC c.base 11)
  stateReg : t.regs.get? .x9 = some c.request.state
  index : t.regs.get? .x19 = some (BitVec.ofNat 64 n)
  count : mappedBytes (p.view t) (address c.request.state peerCountField) 8 =
    c.request.read (address c.request.state peerCountField)

theorem initialHeader {c : Call} {p : Mapping} {s t u : Machine} {save : Fin 5 → Address}
    (e : Entry c p s) (spill : SpillStage c p s t save 5) (start : ScanStart c p s u save) :
    Header c p s u 0 := by
  refine ⟨start.stable, start.loaded, start.pc, start.stateReg, start.indexReg, ?_⟩
  have same : u.mem = t.mem := start.memory.trans spill.memory.symm
  change mappedBytes (p.view u) _ _ = _
  rw [show p.view u = p.view t by simp [Placement.view, same]]
  refine (spilledWordOutside e spill _ ?_).trans (e.stateWord peerCountField ?_)
  · intro i hi x inFrame
    have valid : c.state.Valid := e.geometry.stateSpan
    have inState : c.state.Contains (address c.request.state peerCountField + BitVec.ofNat 64 i) := by
      unfold address
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      apply region_contains_offset c.state valid
      have size := e.geometry.peerTopicLayout.tableFits
      have offset := e.geometry.peerTopicLayout.offsetAfterHeader
      change c.request.peerTopicTable + _ ≤ c.request.bytes at size
      change 2008 ≤ c.request.peerTopicTable at offset
      change peerCountField + i < c.request.bytes
      unfold peerCountField
      omega
    exact (e.frameState x inFrame _ inState).symm
  · have size := e.geometry.peerTopicLayout.tableFits
    have offset := e.geometry.peerTopicLayout.offsetAfterHeader
    change c.request.peerTopicTable + _ ≤ c.request.bytes at size
    change 2008 ≤ c.request.peerTopicTable at offset
    unfold peerCountField
    omega

def branchTarget (c : Call) (n : Nat) : Address :=
  sitePC c.base (if n < c.request.peers then 13 else 31)

theorem comparePeerCount {c : Call} {p : Mapping} {s t : Machine} {n : Nat}
    (e : Entry c p s) (h : Header c p s t n) (bound : n ≤ c.request.peers) :
    ∃ u, ClosedRun c p ([11,12].map (wrapperEvent c n)) t u ∧ Stable p s u ∧ Loaded c p u ∧
      u.regs.get? .PC = some (branchTarget c n) ∧ u.mem = t.mem ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x5 → u.regs.get? r = t.regs.get? r := by
  let countAddr := address c.request.state peerCountField
  let count := c.request.read countAddr
  let stage := advanceRegister c.base 11 t .x5 count
  have arg : (prepare c.base 11 t).regs.get? .x9 = some c.request.state :=
    (prepareRead (by decide)).trans h.stateReg
  have aligned : countAddr.toNat % 8 = 0 := by
    have span := e.geometry.stateSpan
    have align := e.geometry.stateAligned
    have facts := e.geometry.peerTopicLayout
    have off := facts.offsetAfterHeader
    have fits := facts.tableFits
    change c.request.peerTopicTable + _ ≤ c.request.bytes at fits
    change 2008 ≤ c.request.peerTopicTable at off
    change c.request.state.toNat + c.request.bytes ≤ 2^64 at span
    change (c.request.state + 1336#64).toNat % 8 = 0
    rw [BitVec.toNat_add, show (1336#64).toNat = 1336 by rfl, Nat.mod_eq_of_lt (by omega : c.request.state.toNat + 1336 < 2^64)]
    omega
  have load := e.closedLoad h.stable h.loaded 11 h.pc (.Regidx 9) (.Regidx 5) .x5 id 1336
    c.request.state countAddr rfl (readX9 _ _ arg) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    rfl aligned (fun _ => rfl) (by decide) rfl
  change ClosedStep c p t (advanceRegister c.base 11 t .x5 (mappedBytes (p.view t) countAddr 8))
    (observed c.base (siteAt 11) t) ∧ _ at load
  rw [h.count] at load
  obtain ⟨run, stable, loaded⟩ := load
  have loadObs : observed c.base (siteAt 11) t = wrapperEvent c n 11 := by
    change (⟨sitePC c.base 11, _, (t.regs.get? .x9).map (fun a => (false,a + 1336#64,8))⟩ : Observation) = _
    rw [h.stateReg]
    rfl
  let m := prepare c.base 12 stage
  have mStable : Stable p s m := stable.put .nextPC _ rfl
  have stagePC := advancePc c.base 11 12 t .x5 count rfl
  have mPC : m.regs.get? .PC = some (sitePC c.base 12) :=
    (prepareRead (by decide)).trans stagePC
  have mIndex : m.regs.get? .x19 = some (BitVec.ofNat 64 n) :=
    (prepareRead (by decide)).trans
      ((advanceRegOther _ _ _ _ _ (by decide) (by decide) (by decide)).trans h.index)
  have mCount : m.regs.get? .x5 = some count :=
    (prepareRead (by decide)).trans (advanceKnown _ _ _ .x5 _ (by decide))
  have indexRun : (rX_bits (.Regidx 19)).run m = .ok (BitVec.ofNat 64 n) m := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ mIndex]
  have countRun : (rX_bits (.Regidx 5)).run m = .ok count m := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ mCount]
  have targetLocal : sitePC c.base 12 + sign_extend (m := 64) (58#13) = sitePC c.base 31 := by
    change c.base + 30#64 + 58#64 = c.base + 88#64
    rw [BitVec.add_assoc]
    rfl
  have targetEven : Sail.BitVec.access (sitePC c.base 12 + sign_extend (m := 64) (58#13)) 0 = 0#1 := by
    rw [targetLocal]
    exact aligned_offset c.base e.textEven 88 (by decide)
  have selected : branchTaken .BGEU (BitVec.ofNat 64 n) count = decide (c.request.peers ≤ n) := by
    have safe : n < 2^64 := by
      have fit := BitVec.isLt count
      change count.toNat < 2^64 at fit
      change n ≤ count.toNat at bound
      omega
    simp [branchTaken, zopz0zKzJ_u, Sail.BitVec.toNatInt, count, countAddr, Input.peers,
      Nat.mod_eq_of_lt safe]
  let written := if n < c.request.peers then m else put m .nextPC (sitePC c.base 31)
  have effect : ∀ writes : List Peer, (∀ w ∈ writes, PeerSafe c p w.1) →
      (QEvent.RISCV64.executeScalar (siteAt 12).scalar).run (applyPeerWrites m writes) =
      .ok (.Retire_Success ()) (applyPeerWrites (written) writes) := by
    intro writes safe
    have profW := e.profile _ (mStable.trans (Stable.peers m writes (fun w hw => (safe w hw).1)))
    change (execute_BTYPE (58#13) (.Regidx 5) (.Regidx 19) .BGEU).run (applyPeerWrites m writes) = _
    rw [Decay.RISCV64.execute_branch _ _ _ _ _ _ _ _ (by rw [applyPeerWrites_regs]; exact mPC)
      (Commutes.readX _ indexRun writes) (Commutes.readX _ countRun writes) targetEven profW.compressed,
      selected, targetLocal]
    by_cases active : n < c.request.peers
    · simp [active, written, show ¬ c.request.peers ≤ n by omega]
    · simp [active, written, put_peers, show c.request.peers ≤ n by omega]
  have nextPC : written.regs.get? .nextPC = some (branchTarget c n) := by
    by_cases active : n < c.request.peers
    · have advance : sequential c.base 12 = sitePC c.base 13 := by
        change c.base + 30#64 + 4#64 = c.base + 34#64
        rw [BitVec.add_assoc]
        rfl
      simpa [written, branchTarget, active, advance, m, prepare] using read_put stage .nextPC (sequential c.base 12)
    · simpa [written, branchTarget, active] using read_put m .nextPC (sitePC c.base 31)
  let out := put written .PC (branchTarget c n)
  have branch : ClosedStep c p stage out (wrapperEvent c n 12) :=
    e.closedRetire stable loaded 12 stagePC effect _ nextPC
  have writtenStable : Stable p s written := by
    unfold written
    split
    · exact mStable
    · exact mStable.put .nextPC _ rfl
  have writtenMem : written.mem = t.mem := by
    unfold written
    split <;> rfl
  refine ⟨out, .next (loadObs ▸ run) (.next branch (.done _)), writtenStable.put .PC _ rfl,
    loaded.memory writtenMem, read_put _ _ _, writtenMem, ?_⟩
  intro r noPC noNext noCount
  unfold out
  rw [read_put_other _ _ _ _ noPC]
  unfold written
  split
  · exact (prepareRead noNext).trans (advanceRegOther _ _ _ _ _ noPC noNext noCount)
  · rw [read_put_other _ _ _ _ noNext]
    exact (prepareRead noNext).trans (advanceRegOther _ _ _ _ _ noPC noNext noCount)

end Libp2p.FanoutClearTopic.RISCV64
