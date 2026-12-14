import Proofs.KeepOutboundRISCV64LoopState
import Proofs.ListOutboundRISCV64

namespace Libp2p.KeepOutbound.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline
open Discv5.RISCV64.LinuxRAM hiding Placement

open VarintLength.RISCV64 (patchWord applyPeerWrites applyPeerWrites_regs put_patch_commute
  mappedBytes_peers patchWord_commute_peers address_offset patchWord_mem_congr)
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000

variable {c : Call} {p : Mapping} {s t u : Machine}
  {saved : Fin 13 → Address} {i j : Fin 83}


open Sail.ConcurrencyInterfaceV1.PreSail
theorem execute_slli2 (s after : Machine) (value : BitVec 64) (src dst : regidx)
    (read : (rX_bits src).run s = .ok value s)
    (write : (wX_bits dst (value <<< (2 : Nat))).run s = .ok () after) :
    (execute_SHIFTIOP 2 src dst .SLLI).run s =
      .ok (.Retire_Success ()) after := by
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  have bits : Sail.shift_bits_left value
      (Sail.BitVec.extractLsb (2 : BitVec 6) (Int.ofNat Functions.log2_xlen - 1).toNat 0) =
        value <<< (2 : Nat) := by rfl
  erw [bits, write]
  rfl

def ExactStep (c : Call) (p : Mapping) (ev : Observation) (t u : Machine) : Prop :=
  ∀ writes : List (Address × BitVec 8), (∀ w ∈ writes, PeerSafe c p w.1) →
    Step c (applyPeerWrites t writes) ev (applyPeerWrites u writes)

theorem oneAt {c : Call} {p : Mapping} {s t u : Machine} {saved : Fin 13 → Address} {i : Fin 83}
    {ev : Observation} (e : Entry c p s saved) (live : Live c p s t i) (fetched : fetchedStep c.base i t u)
    (event : observed c.base i t = ev) : Step c t ev u := by
  have outside : t.regs.get? .PC ≠ some c.stop := by
    rw [live.pc]
    exact fun eq => outside_return e i (Option.some.inj eq)
  rw [← event]
  exact .caller outside i fetched

theorem exact_register {c : Call} {p : Mapping} {s t : Machine} {saved : Fin 13 → Address} {i : Fin 83}
    {ev : Observation} (e : Entry c p s saved) (live : Live c p s t i) (r : GPR) (x : Address)
    (handler : ∀ writes, (∀ w ∈ writes, PeerSafe c p w.1) →
      let m := prepare c.base i (applyPeerWrites t writes)
      (executeScalar (siteAt i).scalar).run m = .ok (.Retire_Success ()) (put m r.reg (r.cast x)))
    (observation : ∀ writes, observed c.base i (applyPeerWrites t writes) = ev) :
    ExactStep c p ev t (advance c.base i t r x) := by
  intro writes safe
  have ready := live_peers live writes safe
  have fetched := (context e ready.stable ready.image i ready.pc).write_register r.reg _ r.next_ne
    (handler writes safe)
  have edge := oneAt e ready fetched (observation writes)
  simpa only [advance, prepare, put_peers] using edge

end Libp2p.KeepOutbound.RISCV64
