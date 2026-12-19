import Proofs.PeerDownLayout
import Proofs.PeerDownRISCV64Enter
noncomputable section
namespace Libp2p.PeerDown.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 put28)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}




theorem spillDelta (e : Boundary c p s) (mem : t.mem = (spills c p s).mem) :
    Delta p c.stackBytes s t := by
  have d0 := Delta.refl p c.stackBytes s
  have d1 := Delta.word e d0 (a:=c.frame+88) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))
    (fun i hi => Or.inl (e.inFrame _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))) i hi)) (c.caller)
  have d2 := Delta.word e d1 (a:=c.frame+48) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
    (fun i hi => Or.inl (e.inFrame _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) i hi)) (c.a.state)
  have d3 := Delta.word e d2 (a:=c.frame+56) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
    (fun i hi => Or.inl (e.inFrame _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) i hi)) (c.a.request)
  have d4 := Delta.word e d3 (a:=c.frame+64) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))
    (fun i hi => Or.inl (e.inFrame _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) i hi)) (c.a.actions)
  have d5 := Delta.word e d4 (a:=c.frame+72) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))
    (fun i hi => Or.inl (e.inFrame _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) i hi)) (c.a.peer)
  exact d5.same mem

theorem initial (e : Boundary c p s) (mem : t.mem = (spills c p s).mem) :
    Slots c p t := by
  constructor
  all_goals rw [sameRead p mem,spills,saved]
  · rw [loadStore (x:=c.frame+72) (y:=c.frame+88) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (x:=c.frame+64) (y:=c.frame+88) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (x:=c.frame+56) (y:=c.frame+88) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (x:=c.frame+48) (y:=c.frame+88) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (x:=c.frame+88) (y:=c.frame+88) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))) (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))),writeView,if_pos rfl]
  · rw [loadStore (x:=c.frame+72) (y:=c.frame+48) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (x:=c.frame+64) (y:=c.frame+48) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (x:=c.frame+56) (y:=c.frame+48) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (x:=c.frame+48) (y:=c.frame+48) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))),writeView,if_pos rfl]
  · rw [loadStore (x:=c.frame+72) (y:=c.frame+56) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (x:=c.frame+64) (y:=c.frame+56) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (x:=c.frame+56) (y:=c.frame+56) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))),writeView,if_pos rfl]
  · rw [loadStore (x:=c.frame+72) (y:=c.frame+64) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (x:=c.frame+64) (y:=c.frame+64) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))),writeView,if_pos rfl]
  · rw [loadStore (x:=c.frame+72) (y:=c.frame+72) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))),writeView,if_pos rfl]

theorem gossipEntry (e : Boundary c p s) (h : Entered c p s t) (mem : t.mem = (spills c p s).mem) :
    GossipPeerDown.RISCV64.Boundary c.gossip p t := by
  have d := spillDelta e mem
  refine e.gossipEnvironment t h.stable h.initialized (d.widen (Q:=c.owned) (fun _ => Or.inl))
    h.pc h.ra h.sp h.state h.req e.geometry.gossip (prepareGossip e.inputs ?_ ?_)
  · intro x hx
    exact Delta.read e d (fun _ => Or.inl) ⟨rfl,.inr (.inl (Args.childData hx))⟩
      (fun b hb hs => (e.independent _ hs).1 (e.geometry.gossip.withinState x hx b hb))
  · intro x hx
    exact Delta.read e d (fun _ => Or.inl) ⟨rfl,.inr (.inr (.inl hx))⟩
      (fun b hb hs => (e.independent _ hs).2.1 (within48 (e.geometry.gossip.withinInput x hx b hb)))

end Libp2p.PeerDown.RISCV64
