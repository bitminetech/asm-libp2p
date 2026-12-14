import Proofs.QAckedRISCV64Invoke
import Proofs.QAckedRISCV64Arithmetic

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


def reads (c : Call) := ([24,25,26] : List (Fin 48)).map (eventAt c)
def updateSites (c : Call) := ([24,25,26,27,28,29,30,31] : List (Fin 48)).map (eventAt c)
def ptr (c : Call) := c.field c.lookup.slot

omit placement in
theorem ptr_add (c : Call) (hit : c.lookup.result ≠ 0) :
    lookupWord c + c.state = ptr c := by
  have h := c.lookup.result_eq_offset.mp hit
  unfold ptr Call.field lookupWord
  rw [BitVec.add_comm,QStreamOf.Lookup.result,if_pos h.1,if_pos h.2.1,if_pos h.2.2.1,if_pos h.2.2.2]

omit placement in
theorem flightAddr (c : Call) : ptr c + (360#12).signExtend 64 = c.flight :=
  address_offset c.state c.lookup.slot flightField

theorem flightAlign (e : Entry c p s saved) (hit : c.lookup.result ≠ 0) : c.flight.toNat % 8 = 0 := by
  unfold Call.flight Call.field
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),
    Nat.add_mod,e.stateAligned,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),(flight_fits _ hit).2]

theorem loadCounts (e : Entry c p s saved) (hit : c.lookup.result ≠ 0)
    (h : Resumed c p s t saved 24) (off : GPR.x10.get t (lookupWord c)) :
    ∃ u, Prefix c p t (reads c) u ∧ Live c p s u 27 ∧ GPR.x2.get u c.frame ∧
      GPR.x10.get u (ptr c) ∧ GPR.x5.get u (word p s c.flight) ∧
      GPR.x6.get u (word p s (c.ack + 8#64)) ∧ u.mem = t.mem := by
  let m := advance c.base 24 t .x10 (ptr c)
  have add : ClosedStep c p 24 t m := by
    apply closed_register e h.live .x10 (ptr c) _ (fun _ => rfl)
    intro ws _
    exact ShellSize.RISCV64.execute_add _ _ _ _ (lookupWord c) c.state _
      (GPR.read (prepare_get (peer_get off ws))) (GPR.read (prepare_get (peer_get h.state ws)))
      (by rw [ptr_add c hit];exact GPR.write _ .x10 _)
  have here : Live c p s m 25 := live_advance h.live _ _ rfl
  have base : GPR.x10.get m (ptr c) := advance_get _ _ _ _ _
  have flight : word p m c.flight = word p s c.flight :=
    (sameData h.mem p _ 8).trans (offsetOther e (by simp [regions]) (stackState e).symm (flight_span e hit))
  let a := advance c.base 25 m .x5 (word p s c.flight)
  have load : ClosedStep c p 25 m a := closed_load e here .x10 .x5 360 rfl base (flightAddr c)
    (.inr (.inl (flight_span e hit))) (flightAlign e hit) flight rfl
  have at26 : Live c p s a 26 := live_advance here _ _ rfl
  have ack : GPR.x9.get a c.ack := advance_keeps (by decide) (advance_keeps (by decide) h.ack)
  have span : Span (ackRegion c) (c.ack + 8#64) 8 :=
    bytes_span (e.valid _ (by simp [regions])) 8 8 (by change 8+8 ≤ 16;decide)
  have ne : ackRegion c ≠ stackRegion c := fun eq => (by decide : 16 ≠ 128) (congrArg Region.size eq)
  have cnt : word p a (c.ack+8#64) = word p s (c.ack+8#64) :=
    (sameData h.mem p _ 8).trans (offsetOther e (by simp [regions]) ne span)
  have align : (c.ack+8#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),Nat.add_mod,e.ackAligned]
    rfl
  have load2 := closed_load e at26 .x9 .x6 8 rfl ack (a:=c.ack+8#64) rfl (.inr (.inr span)) align cnt rfl
  exact ⟨_,.next add (.next load (.next load2 (.nil _))),live_advance at26 _ _ rfl,
    advance_keeps (by decide) (advance_keeps (by decide) (advance_keeps (by decide) h.stack)),
    advance_keeps (by decide) (advance_keeps (by decide) base),
    advance_keeps (by decide) (advance_get _ _ _ _ _),advance_get _ _ _ _ _,rfl⟩

theorem update (e : Entry c p s saved) (hit : c.lookup.result ≠ 0)
    (h : Resumed c p s t saved 24) (off : GPR.x10.get t (lookupWord c)) :
    ∃ u, Prefix c p t (updateSites c) u ∧ Live c p s u 32 ∧ GPR.x2.get u c.frame ∧
      u.mem = (referenceState c p s saved).mem := by
  obtain ⟨m,loads,at27,sp,base,flight,count,mem⟩ := loadCounts e hit h off
  obtain ⟨a,ops,at31,value,kept,regs⟩ := arithmetic e at27 flight count
  have grant : Writable c c.flight := .inr ⟨hit,rfl⟩
  have store := closed_store e at31 .x5 .x10 360 rfl (regs .x10 (by decide) (by decide) _ base)
    (flightAddr c) grant (flightAlign e hit) value rfl
  refine ⟨_,loads.append (ops.append (.next store (.nil _))),live_store e at31 grant _ rfl,
    store_keeps (regs .x2 (by decide) (by decide) _ sp),?_⟩
  simp only [referenceState,changedWord,if_neg hit]
  exact patchWord_mem_congr a (withOffset c p s saved) (p.physical c.flight) _
    (kept.trans (mem.trans h.mem))

end Libp2p.QAcked.RISCV64
