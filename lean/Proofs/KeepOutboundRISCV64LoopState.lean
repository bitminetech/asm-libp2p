import Proofs.KeepOutboundRISCV64Branch
import Proofs.KeepOutboundSimulation

namespace Libp2p.KeepOutbound.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline
open Discv5.RISCV64.LinuxRAM hiding Placement
open Reference.KeepOutbound
open VarintLength.RISCV64 (patchWord applyPeerWrites applyPeerWrites_regs put_patch_commute
  mappedBytes_peers patchWord_commute_peers address_offset patchWord_mem_congr)
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000

variable {c : Call} {p : Mapping} {s t u : Machine}
  {saved : Fin 13 → Address} {i j : Fin 83}


abbrev N (n : Nat) := BitVec.ofNat 64 n

variable {q : Cursor} {ps : List Peer} {x y z : Nat}

structure Body (c : Call) (p : Mapping) (s : Machine) (saved : Fin 13 → Address)
    (q : Cursor) (t : Machine) : Prop where
  data : Data c p s saved q.peers t
  sp : GPR.x2.get t c.frame
  array : GPR.x9.get t c.array
  held : GPR.x18.get t (N (prefixSize c.input))
  size : GPR.x19.get t (N c.input.peers.length)
  total : GPR.x20.get t (N q.total)
  forward : GPR.x21.get t (N q.i)
  reverse : q.phase ≠ .count → GPR.x22.get t (N q.j)
  quota : GPR.x23.get t (N c.input.quota)
  node : GPR.x24.get t c.state

def headSite : Phase → Fin 83
  | .count => 23
  | .forward => 36
  | .reverse => 46

def Inv (c : Call) (p : Mapping) (s : Machine) (saved : Fin 13 → Address)
    (q : Cursor) (t : Machine) := Body c p s saved q t ∧ Live c p s t (headSite q.phase)

def Done (c : Call) (p : Mapping) (s : Machine) (saved : Fin 13 → Address)
    (ps : List Peer) (t : Machine) :=
  Live c p s t 67 ∧ GPR.x2.get t c.frame ∧ Data c p s saved ps t

theorem Body.flow (h : Body c p s saved q t) (f : Flow c p s t u i j) :
    Body c p s saved q u :=
  ⟨h.data.same f.mem,f.regs h.sp,f.regs h.array,f.regs h.held,f.regs h.size,f.regs h.total,
    f.regs h.forward,fun ph => f.regs (h.reverse ph),f.regs h.quota,f.regs h.node⟩

theorem Body.temp (h : Body c p s saved q t) (i : Fin 83) (r : GPR) (x : Address)
    (ok : r = .x5 ∨ r = .x6 ∨ r = .x7 ∨ r = .x10 ∨ r = .x11 ∨ r = .x12 ∨ r = .x13 ∨ r = .x28) :
    Body c p s saved q (advance c.base i t r x) := by
  have other : ∀ k : GPR, k ∈ [.x2,.x9,.x18,.x19,.x20,.x21,.x22,.x23,.x24] →
      k.reg ≠ r.reg := by
    rcases ok with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> intro k hk <;>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hk <;>
      rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  exact ⟨h.data.same rfl,advance_keeps (other _ (by decide)) h.sp,
    advance_keeps (other _ (by decide)) h.array,advance_keeps (other _ (by decide)) h.held,
    advance_keeps (other _ (by decide)) h.size,advance_keeps (other _ (by decide)) h.total,
    advance_keeps (other _ (by decide)) h.forward,fun ph => advance_keeps (other _ (by decide)) (h.reverse ph),
    advance_keeps (other _ (by decide)) h.quota,advance_keeps (other _ (by decide)) h.node⟩

theorem Entry.small (e : Entry c p s saved) : c.input.peers.length ≤ 65535 :=
  Nat.le_trans e.listSize e.layout.countBound

theorem Entry.prefixBound (e : Entry c p s saved) : prefixSize c.input ≤ 65535 :=
  Nat.le_trans (Nat.min_le_right _ _) e.small

theorem Entry.quotaBound (e : Entry c p s saved) : c.input.quota < 2^64 := by
  rw [← e.quota];exact BitVec.isLt _

theorem Entry.heldBound (e : Entry c p s saved) : c.input.kept < 2^64 := by
  rw [← e.held];exact BitVec.isLt _

theorem N_eq {v : Address} (h : v.toNat = x) : v = N x := by
  rw [← h];simp [N]

theorem N_val (h : x < 2^64) : (N x).toNat = x := by
  rw [N,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]

theorem N_add (x y : Nat) : N x + N y = N (x+y) := (BitVec.ofNat_add ..).symm

theorem N_inc (x : Nat) : N x + (1#12).signExtend 64 = N (x+1) := N_add x 1

theorem closed_zero (e : Entry c p s saved) (h : Live c p s t i) (dst : GPR)
    (shape : (siteAt i).scalar = .ITYPE (0,.Regidx 0,.Regidx dst.idx,.ADDI))
    (silent : (eventAt c i).data = none) :
    ClosedStep c p i t (advance c.base i t dst 0) := by
  apply closed_register e h dst 0
  · intro w _
    rw [shape]
    exact ShellSize.RISCV64.execute_addi _ _ _ _ 0 0 (zero_read _) (dst.write _ _)
  · intro writes
    unfold observed
    rw [shape]
    exact (show (⟨(eventAt c i).pc,(eventAt c i).granules,none⟩ : Observation) = eventAt c i from
      by rw [← silent])

end Libp2p.KeepOutbound.RISCV64
