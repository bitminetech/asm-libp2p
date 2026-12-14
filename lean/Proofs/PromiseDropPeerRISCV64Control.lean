import Proofs.PromiseDropPeerRISCV64Locality
import Proofs.QEventRISCV64Support
import Proofs.DecayRISCV64Retire
import Proofs.QEventRISCV64Interleavings

noncomputable section
namespace Libp2p.PromiseDropPeer.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation applyPeerWrites_regs put_peers)
open VarintLength.RISCV64 (applyPeerWrites patchWord mappedBytes_peers patchWord_commute_peers
  region_contains_offset view_patch_peer patchByte)

set_option maxRecDepth 30000
set_option maxHeartbeats 2500000


theorem Entry.closedRetire {c : Call} {p : Mapping} {s t written : Machine} (e : Entry c p s)
    (stable : Stable p s t) (loaded : Loaded c p t) (i : Fin 12)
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

theorem readyAddress (base : Address) (i j : Fin 12)
    (ok : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    sequential base i = sitePC base j := by
  rw [sequential, sitePC, sitePC, BitVec.add_assoc, ← BitVec.ofNat_add, ok]

theorem advancePc (base : Address) (i j : Fin 12) (s : Machine) (r : Register)
    (word : RegisterType r) (ok : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    (advanceRegister base i s r word).regs.get? .PC = some (sitePC base j) := by
  rw [← readyAddress base i j ok]
  exact read_put _ _ _

theorem advanceKnown (base : Address) (i : Fin 12) (s : Machine) (r : Register)
    (word : RegisterType r) (apart : r ≠ .PC) :
    (advanceRegister base i s r word).regs.get? r = some word := by
  unfold advanceRegister
  rw [read_put_other _ _ _ _ apart]
  exact read_put _ _ _

theorem prepareRead {base : Address} {i : Fin 12} {s : Machine}
    {reg : Register} (apart : reg ≠ .nextPC) :
    (prepare base i s).regs.get? reg = s.regs.get? reg :=
  read_put_other _ _ _ _ apart

theorem advanceRegOther (base : Address) (i : Fin 12) (s : Machine)
    (reg : Register) (value : RegisterType reg) {q : Register}
    (otherPC : q ≠ .PC) (otherNext : q ≠ .nextPC) (otherReg : q ≠ reg) :
    (advanceRegister base i s reg value).regs.get? q = s.regs.get? q := by
  unfold advanceRegister
  rw [read_put_other _ _ _ _ otherPC, read_put_other _ _ _ _ otherReg, prepareRead otherNext]

theorem storeOther (p : Mapping) (base : Address) (i : Fin 12) (s : Machine)
    (a v : Address) {q : Register} (otherPC : q ≠ .PC) (otherNext : q ≠ .nextPC) :
    (storeAdvanced p base i s a v).regs.get? q = s.regs.get? q := by
  unfold storeAdvanced
  rw [read_put_other _ _ _ _ otherPC]
  change (prepare base i s).regs.get? q = _
  exact prepareRead otherNext

theorem peerPut (s : Machine) (r : Register) (v : RegisterType r) (ws : List Peer) :
    put (applyPeerWrites s ws) r v = applyPeerWrites (put s r v) ws :=
  put_peers s r v ws

theorem read1 (m : Machine) (v : Address) (live : m.regs.get? .x1 = some v) :
    (rX_bits (.Regidx 1)).run m = .ok v m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x1 _ live] <;>
    exact run_read m .x1 _ live

theorem read10 (m : Machine) (v : Address) (live : m.regs.get? .x10 = some v) :
    (rX_bits (.Regidx 10)).run m = .ok v m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x10 _ live] <;>
    exact run_read m .x10 _ live

theorem read11 (m : Machine) (v : Address) (live : m.regs.get? .x11 = some v) :
    (rX_bits (.Regidx 11)).run m = .ok v m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x11 _ live] <;>
    exact run_read m .x11 _ live

theorem read13 (m : Machine) (v : Address) (live : m.regs.get? .x13 = some v) :
    (rX_bits (.Regidx 13)).run m = .ok v m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x13 _ live] <;>
    exact run_read m .x13 _ live

theorem read14 (m : Machine) (v : Address) (live : m.regs.get? .x14 = some v) :
    (rX_bits (.Regidx 14)).run m = .ok v m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x14 _ live] <;>
    exact run_read m .x14 _ live

theorem read15 (m : Machine) (v : Address) (live : m.regs.get? .x15 = some v) :
    (rX_bits (.Regidx 15)).run m = .ok v m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x15 _ live] <;>
    exact run_read m .x15 _ live

theorem stateAddressAligned {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s) {o : Nat}
    (fit : o + 8 ≤ c.bytes) (aligned : o % 8 = 0) :
    (address c.stateBase o).toNat % 8 = 0 := by
  have space := e.geometry.stateSpan
  have state := e.geometry.stateAligned
  unfold address
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : o < 2^64),
    Nat.mod_eq_of_lt (by omega : c.stateBase.toNat + o < 2^64)]
  omega

end Libp2p.PromiseDropPeer.RISCV64
