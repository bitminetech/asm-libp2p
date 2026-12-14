import Proofs.GossipInReadyRISCV64Snapshot
import Proofs.QEventRISCV64Support
import Proofs.DecayRISCV64Retire
import Proofs.QEventRISCV64Interleavings

noncomputable section
namespace Libp2p.GossipInReady.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation applyPeerWrites_regs put_peers)
open VarintLength.RISCV64 (applyPeerWrites patchWord mappedBytes_peers patchWord_commute_peers
  region_contains_offset view_patch_peer patchByte)

set_option maxRecDepth 30000
set_option maxHeartbeats 2500000


theorem Entry.closedRetire {c : Call} {p : Mapping} {s t written : Machine} (e : Entry c p s)
    (stable : Stable p s t) (loaded : Loaded c p t) (i : Fin 27)
    (pc : t.regs.get? .PC = some (sitePC c.base i))
    (effect : ∀ writes : List Peer, (∀ w ∈ writes, PeerSafe c p w.1) →
      (QEvent.RISCV64.executeScalar (siteAt i).scalar).run
        (applyPeerWrites (prepare c.base i t) writes) =
        .ok (.Retire_Success ()) (applyPeerWrites written writes))
    (target : Address) (next : written.regs.get? .nextPC = some target) :
    ClosedStep c p t (put written .PC target) (observed c.base (siteAt i) t) := by
  intro writes safe
  have st := stable.trans (Stable.peers t writes (fun w hw => (safe w hw).1))
  have code := loaded.peers e writes safe
  have act := effect writes safe
  rw [← prepare_peers] at act
  rw [← observed_peers c.base i t writes, ← put_peers]
  exact e.retire st code i (by rw [applyPeerWrites_regs,pc]) act _
    (by rw [applyPeerWrites_regs,next])

theorem ClosedRun.append {c : Call} {p : Mapping} {s t u : Machine} {left right}
    (a : ClosedRun c p left s t) (b : ClosedRun c p right t u) :
    ClosedRun c p (left ++ right) s u := by
  induction a with
  | done => exact b
  | next edge _ ih => exact .next edge (ih b)

theorem readyAddress (base : Address) (i j : Fin 27)
    (ok : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    sequential base i = sitePC base j := by
  rw [sequential, sitePC, sitePC, BitVec.add_assoc, ← BitVec.ofNat_add, ok]

theorem advancePc (base : Address) (i j : Fin 27) (s : Machine) (r : Register)
    (word : RegisterType r) (ok : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    (advanceRegister base i s r word).regs.get? .PC = some (sitePC base j) := by
  rw [← readyAddress base i j ok]
  exact read_put _ _ _

theorem advanceKnown (base : Address) (i : Fin 27) (s : Machine) (r : Register)
    (word : RegisterType r) (apart : r ≠ .PC) :
    (advanceRegister base i s r word).regs.get? r = some word := by
  unfold advanceRegister
  rw [read_put_other _ _ _ _ apart]
  exact read_put _ _ _

theorem prepareRead {base : Address} {i : Fin 27} {s : Machine}
    {reg : Register} (apart : reg ≠ .nextPC) :
    (prepare base i s).regs.get? reg = s.regs.get? reg :=
  read_put_other _ _ _ _ apart

theorem advanceRegOther (base : Address) (i : Fin 27) (s : Machine)
    (reg : Register) (value : RegisterType reg) {q : Register}
    (otherPC : q ≠ .PC) (otherNext : q ≠ .nextPC) (otherReg : q ≠ reg) :
    (advanceRegister base i s reg value).regs.get? q = s.regs.get? q := by
  unfold advanceRegister
  rw [read_put_other _ _ _ _ otherPC, read_put_other _ _ _ _ otherReg, prepareRead otherNext]

theorem storeOther (p : Mapping) (base : Address) (i : Fin 27) (s : Machine)
    (a v : Address) {q : Register} (otherPC : q ≠ .PC) (otherNext : q ≠ .nextPC) :
    (storeAdvanced p base i s a v).regs.get? q = s.regs.get? q := by
  unfold storeAdvanced
  rw [read_put_other _ _ _ _ otherPC]
  change (prepare base i s).regs.get? q = _
  exact prepareRead otherNext

theorem initialStack {c : Call} {p : Mapping} {s : Machine} (b : Entry c p s) :
    let t := advanceRegister c.base 0 s .x2 c.frameBase
    ClosedStep c p s t (wrapperEvent c 0) ∧ Stable p s t ∧ Loaded c p t ∧
      t.regs.get? .PC = some (sitePC c.base 1) ∧ t.regs.get? .x2 = some c.frameBase := by
  have atStart : s.regs.get? .PC = some (sitePC c.base 0) := by
    change s.regs.get? .PC = some (c.base + 0#64)
    rw [BitVec.add_zero]
    exact b.pc
  have loaded : Loaded c p s := ⟨b.wrapper,b.streamImage,b.peerImage⟩
  have stable := Stable.refl p s
  have sp : c.frameBase = c.stack + (-48#64) := (BitVec.add_neg_eq_sub (x := c.stack) (y := 48#64)).symm
  have old : (prepare c.base 0 s).regs.get? .x2 = some c.stack := by
    rw [prepareRead (by decide)]
    exact b.stackReg
  have effect : (QEvent.RISCV64.executeScalar (siteAt 0).scalar).run (prepare c.base 0 s) =
      .ok (.Retire_Success ()) (put (prepare c.base 0 s) .x2 c.frameBase) := by
    rw [sp]
    exact MplexHeader.RISCV64.execute_stack_adjust _ c.stack (-48#12) old
  refine ⟨b.closedWriteRegister stable loaded 0 atStart .x2 c.frameBase (by decide) effect,
    advance_stable stable c.base 0 .x2 c.frameBase rfl, loaded.memory rfl, ?_, ?_⟩
  · have follows : sequential c.base 0 = sitePC c.base 1 := by
      change c.base + 0#64 + 2#64 = c.base + 2#64
      simp
    rw [← follows]
    exact read_put _ _ _
  · change (put (put (prepare c.base 0 s) .x2 c.frameBase) .PC (sequential c.base 0)).regs.get? .x2 = _
    rw [read_put_other _ _ _ _ (by decide)]
    exact read_put _ _ _

theorem peerPut (s : Machine) (r : Register) (v : RegisterType r) (ws : List Peer) :
    put (applyPeerWrites s ws) r v = applyPeerWrites (put s r v) ws :=
  put_peers s r v ws

theorem read1 (m : Machine) (v : Address) (live : m.regs.get? .x1 = some v) :
    (rX_bits (.Regidx 1)).run m = .ok v m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x1 _ live] <;>
    exact run_read m .x1 _ live

theorem read2 (m : Machine) (v : Address) (live : m.regs.get? .x2 = some v) :
    (rX_bits (.Regidx 2)).run m = .ok v m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x2 _ live] <;>
    exact run_read m .x2 _ live

theorem read5 (m : Machine) (v : Address) (live : m.regs.get? .x5 = some v) :
    (rX_bits (.Regidx 5)).run m = .ok v m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x5 _ live] <;>
    exact run_read m .x5 _ live

theorem read6 (m : Machine) (v : Address) (live : m.regs.get? .x6 = some v) :
    (rX_bits (.Regidx 6)).run m = .ok v m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x6 _ live] <;>
    exact run_read m .x6 _ live

theorem read10 (m : Machine) (v : Address) (live : m.regs.get? .x10 = some v) :
    (rX_bits (.Regidx 10)).run m = .ok v m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x10 _ live] <;>
    exact run_read m .x10 _ live

theorem read11 (m : Machine) (v : Address) (live : m.regs.get? .x11 = some v) :
    (rX_bits (.Regidx 11)).run m = .ok v m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x11 _ live] <;>
    exact run_read m .x11 _ live

theorem stateAddressAligned {i : Input} (g : i.Geometry) {o : Nat}
    (fit : o + 8 ≤ i.bytes) (aligned : o % 8 = 0) :
    (address i.state o).toNat % 8 = 0 := by
  have space := g.stateSpan
  have state := g.stateAligned
  unfold address
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : o < 2^64),
    Nat.mod_eq_of_lt (by omega : i.state.toNat + o < 2^64)]
  omega

end Libp2p.GossipInReady.RISCV64
