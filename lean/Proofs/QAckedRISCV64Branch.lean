import Proofs.QAckedRISCV64Invoke

namespace Libp2p.QAcked.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline
open Discv5.RISCV64.LinuxRAM hiding Placement
open Handle.RISCV64 (Machine)
open QStreamOf.RISCV64 (Observation)
open VarintLength.RISCV64 (patchWord applyPeerWrites applyPeerWrites_regs put_patch_commute
  mappedBytes_peers patchWord_commute_peers address_offset patchWord_mem_congr)
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000

variable [placement : Placement] {c : Call} {p : Mapping} {s t u : Machine}
  {saved : Fin 13 → Address} {i j : Fin 48}


def after (c : Call) (t : Machine) :=
  if c.lookup.result = 0 then taken c.base 23 t (sitePC c.base 32) else fall c.base 23 t

def dest (c : Call) : Fin 48 := if c.lookup.result = 0 then 32 else 24

theorem branchEdge (e : Entry c p s saved) (h : Resumed c p s t saved 23)
    (reg : GPR.x10.get t (lookupWord c)) : ClosedStep c p 23 t (after c t) := by
  intro ws safe
  let m := prepare c.base 23 (applyPeerWrites t ws)
  have here := live_peers h.live ws safe
  have st : Stable p s m := stable_put here.stable .nextPC _ rfl
  have pc : m.regs.get? .PC = some (sitePC c.base 23) :=
    (read_put_other _ _ _ _ (by decide)).trans here.pc
  have target : sitePC c.base 23 + sign_extend (m:=64) (30#13) = sitePC c.base 32 := by
    change c.base + 48#64 + 30#64 = c.base + 78#64
    rw [BitVec.add_assoc];rfl
  have even : Sail.BitVec.access (sitePC c.base 32) 0 = 0#1 := by
    apply halfword_aligned_of_toNat
    change (c.base + 78#64).toNat % 2 = 0
    rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
    have := e.codeEven
    change (c.base.toNat + 78) % 2 = 0
    omega
  have edge := QStreamOf.RISCV64.execute_beq m _ (lookupWord c) (0#64) (.Regidx 10) (.Regidx 0)
    30 (sitePC c.base 32) pc (GPR.read (prepare_get (base:=c.base) (i:=23) (peer_get reg ws)))
    (zero_read m) target even (e.profile m st).1
  have ready := context e here.stable here.image 23 here.pc
  by_cases miss : c.lookup.result = 0
  · rw [if_pos ((wordZero e).mpr miss)] at edge
    have eff : (executeScalar (siteAt 23).scalar).run m =
      .ok (.Retire_Success ()) (put m .nextPC (sitePC c.base 32)) := edge
    have step := ready.retire eff _ (read_put _ _ _)
    simpa only [after,if_pos miss,m,taken,prepare,put_peers] using one e here step rfl
  · rw [if_neg (mt (wordZero e).mp miss)] at edge
    have eff : (executeScalar (siteAt 23).scalar).run m = .ok (.Retire_Success ()) m := edge
    have step := ready.retire eff (sequential c.base 23) (read_put _ _ _)
    simpa only [after,if_neg miss,m,fall,prepare,put_peers] using one e here step rfl

theorem branch_keeps {r : GPR} {x : Address} (h : r.get t x) : r.get (after c t) x := by
  unfold after
  split
  · unfold GPR.get taken
    rw [read_put_other _ _ _ _ r.pc_ne.symm, read_put_other _ _ _ _ r.next_ne.symm]
    exact prepare_get h
  · unfold GPR.get fall
    rw [read_put_other _ _ _ _ r.pc_ne.symm]
    exact prepare_get h

theorem branchReady (h : Resumed c p s t saved 23) :
    Resumed c p s (after c t) saved (dest c) := by
  refine ⟨?_,?_,branch_keeps h.stack,branch_keeps h.ack,branch_keeps h.state⟩
  · unfold after dest
    split
    · exact ⟨stable_put (stable_put (stable_put h.live.stable .nextPC _ rfl) .nextPC _ rfl)
        .PC _ rfl,h.live.image,read_put _ _ _⟩
    · exact ⟨stable_put (stable_put h.live.stable .nextPC _ rfl) .PC _ rfl,h.live.image,
        (read_put _ _ _).trans (congrArg some (pc_next c.base 23 24 rfl))⟩
  · unfold after
    split <;> exact h.mem

end Libp2p.QAcked.RISCV64
