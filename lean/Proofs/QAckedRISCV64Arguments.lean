import Proofs.QAckedRISCV64Jump
import Proofs.QAckedRISCV64Saved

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

structure Ready (c : Call) (p : Mapping) (s u : Machine) (saved : Fin 13 → Address) : Prop where
  st : Stable p s u
  img : ImageMapped (p.view u) c.base
  mem : u.mem = (withInput c p s saved).mem
  pc : u.regs.get? .PC = some c.leaf.base
  link : u.regs.get? .x1 = some c.leaf.stop
  stack : GPR.x2.get u c.frame
  ack : GPR.x9.get u c.ack
  state : GPR.x18.get u c.state
  baseArg : GPR.x10.get u c.state
  input : GPR.x11.get u (c.slot 14)
  output : GPR.x12.get u (c.slot 15)

theorem arguments (e : Entry c p s saved) (h : Saving c p s t saved 13) :
    ∃ u, Prefix c p t ((setupPath.drop 14).map (eventAt c)) u ∧ Ready c p s u saved := by
  let t14 := t
  have h14 : Live c p s t14 14 := h.atPC
  have mem := h.mem
  rw [spillAll] at mem
  have ackSpan : Span (ackRegion c) c.ack 8 :=
    fun k hk => VarintLength.RISCV64.region_contains_offset _ (e.valid _ (by simp [regions])) k
      (by change k < 16;omega)
  have ne : ackRegion c ≠ stackRegion c := fun eq => (by decide : 16 ≠ 128) (congrArg Region.size eq)
  have data : word p t c.ack = c.lookup.handle :=
    (sameData mem p _ 8).trans ((storedOther e (by simp [regions]) ne ackSpan).trans e.handleWord)
  have grant : Writable c (c.slot 14) := .inl ⟨14,rfl⟩
  let t15 := advance c.base 14 t14 .x9 c.ack
  have a14 : ClosedStep c p 14 t14 t15 :=
    closed_move e h14 .x10 .x9 rfl h.input rfl
  have h15 : Live c p s t15 15 := live_advance h14 .x9 c.ack rfl
  let t16 := advance c.base 15 t15 .x18 c.state
  have a15 : ClosedStep c p 15 t15 t16 :=
    closed_move e h15 .x11 .x18 rfl (advance_keeps (by decide) h.state) rfl
  have h16 : Live c p s t16 16 := live_advance h15 .x18 c.state rfl
  let t17 := advance c.base 16 t16 .x10 c.lookup.handle
  have a16 : ClosedStep c p 16 t16 t17 :=
    closed_load e h16 .x9 .x10 0 rfl (advance_keeps (by decide) (advance_get c.base 14 t14 .x9 c.ack)) (BitVec.add_zero _) (.inr (.inr ackSpan)) e.ackAligned data rfl
  have h17 : Live c p s t17 17 := live_advance h16 .x10 c.lookup.handle rfl
  let t18 := storeAdvance p c.base 17 t17 (c.slot 14) c.lookup.handle
  have a17 : ClosedStep c p 17 t17 t18 :=
    closed_store e h17 .x10 .x2 112 rfl (advance_keeps (by decide) (advance_keeps (by decide) (advance_keeps (by decide) h.sp))) (a:=c.slot 14) rfl grant (slot_aligned e 14) (advance_get c.base 16 t16 .x10 c.lookup.handle) rfl
  have h18 : Live c p s t18 18 := live_store e h17 grant c.lookup.handle rfl
  let t19 := advance c.base 18 t18 .x10 c.state
  have a18 : ClosedStep c p 18 t18 t19 :=
    closed_move e h18 .x18 .x10 rfl (store_keeps (advance_keeps (by decide) (advance_get c.base 15 t15 .x18 c.state))) rfl
  have h19 : Live c p s t19 19 := live_advance h18 .x10 c.state rfl
  let t20 := advance c.base 19 t19 .x11 (c.slot 14)
  have a19 : ClosedStep c p 19 t19 t20 :=
    closed_addi e h19 .x2 .x11 112 rfl (advance_keeps (by decide) (store_keeps (advance_keeps (by decide) (advance_keeps (by decide) (advance_keeps (by decide) h.sp))))) (y:=c.slot 14) rfl rfl
  have h20 : Live c p s t20 20 := live_advance h19 .x11 (c.slot 14) rfl
  let t21 := advance c.base 20 t20 .x12 (c.slot 15)
  have a20 : ClosedStep c p 20 t20 t21 :=
    closed_addi e h20 .x2 .x12 120 rfl (advance_keeps (by decide) (advance_keeps (by decide) (store_keeps (advance_keeps (by decide) (advance_keeps (by decide) (advance_keeps (by decide) h.sp)))))) (y:=c.slot 15) rfl rfl
  have h21 : Live c p s t21 21 := live_advance h20 .x12 (c.slot 15) rfl
  have a21 := jump e h21
  let u := enter c t21
  have out : u.mem = (withInput c p s saved).mem :=
    patchWord_mem_congr t (stored c p s saved) (p.physical (c.slot 14)) c.lookup.handle mem
  refine ⟨u,.next a14 (.next a15 (.next a16 (.next a17 (.next a18 (.next a19 (.next a20 (.next a21 (.nil _)))))))),?_,h21.image,out,read_put _ _ _,?_,
    enter_keeps (by decide) (advance_keeps (by decide) (advance_keeps (by decide) (advance_keeps (by decide) (store_keeps (advance_keeps (by decide) (advance_keeps (by decide) (advance_keeps (by decide) h.sp))))))),
    enter_keeps (by decide) (advance_keeps (by decide) (advance_keeps (by decide) (advance_keeps (by decide) (store_keeps (advance_keeps (by decide) (advance_keeps (by decide) (advance_get c.base 14 t14 .x9 c.ack))))))),
    enter_keeps (by decide) (advance_keeps (by decide) (advance_keeps (by decide) (advance_keeps (by decide) (store_keeps (advance_keeps (by decide) (advance_get c.base 15 t15 .x18 c.state)))))),
    enter_keeps (by decide) (advance_keeps (by decide) (advance_keeps (by decide) (advance_get c.base 18 t18 .x10 c.state))),
    enter_keeps (by decide) (advance_keeps (by decide) (advance_get c.base 19 t19 .x11 (c.slot 14))),
    enter_keeps (by decide) (advance_get c.base 20 t20 .x12 (c.slot 15))⟩
  · exact stable_put (stable_put (stable_put (stable_put h21.stable .nextPC _ rfl)
      .nextPC _ rfl) .x1 _ rfl) .PC _ rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

end Libp2p.QAcked.RISCV64
