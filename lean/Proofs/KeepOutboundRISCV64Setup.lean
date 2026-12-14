import Proofs.KeepOutboundRISCV64Child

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


variable {q : Cursor} {ps : List Peer} {v : Peer} {d : Fin 3} {k : Nat}

def prep (d : Fin 3) (n : Nat) : Fin 83 :=
  Fin.ofNat 83 ((match d with | 0 => 24 | 1 => 38 | 2 => 48) + n)

def source (d : Fin 3) : GPR := if d = 2 then .x22 else .x21

def prepTrace (c : Call) (d : Fin 3) : List Observation :=
  [eventAt c (prep d 0),eventAt c (prep d 1),eventAt c (prep d 2),
   eventAt c (prep d 3),eventAt c (prep d 4),eventAt c (callSite d)]

structure Ready (c : Call) (p : Mapping) (s t : Machine) (saved : Fin 13 → Address)
    (q : Cursor) (d : Fin 3) (k : Nat) : Prop where
  stable : Stable p s t
  body : Body c p s saved q t
  pc : t.regs.get? .PC = some (outboundBase c.base)
  array : GPR.x10.get t c.array
  input : GPR.x11.get t (c.slot 14)
  node : GPR.x12.get t c.state
  output : GPR.x13.get t (c.slot 15)
  link : t.regs.get? .x1 = some (resumePC c d)
  index : word p t (c.slot 14) = N k

theorem Body.push (h : Body c p s saved q t) (e : Entry c p s saved) (i : Fin 83)
    (l : Fin 16) (hl : 13 ≤ l.val) (value : Address) :
    Body c p s saved q (storeAdvance p c.base i t (c.slot l) value) :=
  ⟨(h.data.slot e l hl value).same rfl,store_keeps h.sp,store_keeps h.array,store_keeps h.held,
    store_keeps h.size,store_keeps h.total,store_keeps h.forward,fun ph => store_keeps (h.reverse ph),
    store_keeps h.quota,store_keeps h.node⟩

theorem Body.enter (h : Body c p s saved q t) (d : Fin 3) :
    Body c p s saved q (RISCV64.enter c d t) :=
  ⟨h.data.same rfl,enter_keeps (by decide) h.sp,enter_keeps (by decide) h.array,
    enter_keeps (by decide) h.held,enter_keeps (by decide) h.size,enter_keeps (by decide) h.total,
    enter_keeps (by decide) h.forward,fun ph => enter_keeps (by decide) (h.reverse ph),
    enter_keeps (by decide) h.quota,enter_keeps (by decide) h.node⟩

private theorem prepNext (d : Fin 3) (n : Fin 5) :
    (siteAt (prep d n.val)).offset + (siteAt (prep d n.val)).encoding.width =
      (siteAt (prep d (n.val+1))).offset := by
  have ds : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  have ns : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases ds with rfl|rfl|rfl <;> rcases ns with rfl|rfl|rfl|rfl|rfl <;> rfl

local macro "lookup_site " d:ident : tactic =>
  `(tactic|
    (have choices : $d = 0 ∨ $d = 1 ∨ $d = 2 := by omega
     rcases choices with h|h|h <;> rw [h] <;> rfl))

theorem prepareCall (e : Entry c p s saved) (h : Body c p s saved q t)
    (d : Fin 3) (live : Live c p s t (prep d 0)) (ix : (source d).get t (N k)) :
    ∃ u, Prefix c p t (prepTrace c d) u ∧ Ready c p s u saved q d k := by
  have w : Writable c (c.slot 14) := ⟨14,rfl⟩
  let t1 := storeAdvance p c.base (prep d 0) t (c.slot 14) (N k)
  have a0 : ClosedStep c p (prep d 0) t t1 :=
    closed_store e live (source d) .x2 112 (by lookup_site d) h.sp rfl w (slot_aligned e 14) ix (by lookup_site d)
  have l1 : Live c p s t1 (prep d 1) := live_store e live w _ (prepNext d 0)
  have h1 := h.push e (prep d 0) 14 (by decide) (N k)
  let t2 := advance c.base (prep d 1) t1 .x10 c.array
  have a1 : ClosedStep c p (prep d 1) t1 t2 :=
    closed_move e l1 .x9 .x10 (by lookup_site d) h1.array (by lookup_site d)
  have l2 : Live c p s t2 (prep d 2) := live_advance l1 _ _ (prepNext d 1)
  have h2 := h1.temp (prep d 1) .x10 c.array (by decide)
  let t3 := advance c.base (prep d 2) t2 .x11 (c.slot 14)
  have a2 : ClosedStep c p (prep d 2) t2 t3 :=
    closed_addi e l2 .x2 .x11 112 (by lookup_site d) h2.sp rfl (by lookup_site d)
  have l3 : Live c p s t3 (prep d 3) := live_advance l2 _ _ (prepNext d 2)
  have h3 := h2.temp (prep d 2) .x11 (c.slot 14) (by decide)
  let t4 := advance c.base (prep d 3) t3 .x12 c.state
  have a3 : ClosedStep c p (prep d 3) t3 t4 :=
    closed_move e l3 .x24 .x12 (by lookup_site d) h3.node (by lookup_site d)
  have l4 : Live c p s t4 (prep d 4) := live_advance l3 _ _ (prepNext d 3)
  have h4 := h3.temp (prep d 3) .x12 c.state (by decide)
  let t5 := advance c.base (prep d 4) t4 .x13 (c.slot 15)
  have a4 : ClosedStep c p (prep d 4) t4 t5 :=
    closed_addi e l4 .x2 .x13 120 (by lookup_site d) h4.sp rfl (by lookup_site d)
  have l5 : Live c p s t5 (prep d 5) := live_advance l4 _ _ (prepNext d 4)
  have h5 := h4.temp (prep d 4) .x13 (c.slot 15) (by decide)
  rw [show prep d 5 = callSite d from by lookup_site d] at l5
  have a5 := jump e d l5
  refine ⟨enter c d t5,.next a0 (.next a1 (.next a2 (.next a3 (.next a4 (.next a5 (.nil _)))))),
    stable_put (stable_put (stable_put (stable_put l5.stable .nextPC _ rfl) .nextPC _ rfl) .x1 _ rfl) .PC _ rfl,
    h5.enter d,read_put _ _ _,?_,?_,?_,?_,(read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _),?_⟩
  · exact enter_keeps (by decide) (advance_keeps (by decide) (advance_keeps (by decide) (advance_keeps (by decide) (advance_get _ _ _ _ _))))
  · exact enter_keeps (by decide) (advance_keeps (by decide) (advance_keeps (by decide) (advance_get _ _ _ _ _)))
  · exact enter_keeps (by decide) (advance_keeps (by decide) (advance_get _ _ _ _ _))
  · exact enter_keeps (by decide) (advance_get _ _ _ _ _)
  · exact (sameData (show (enter c d t5).mem = (patchWord t (p.physical (c.slot 14)) (N k)).mem from rfl) p _ _).trans
      (read_slot e 14 _ _)

end Libp2p.KeepOutbound.RISCV64
