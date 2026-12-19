import Proofs.PeerDownRISCV64CopyJob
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



theorem jobFrame (e : Boundary c p s) (slots : Slots c p t)
    (mem : u.mem = (storeWord p (storeWord p (storeWord p (storeWord p (storeWord p (storeWord p t (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0)) (c.frame+32) (0)) (c.frame+40) (word c.a.q.id.length)).mem) :
    Delta p c.stackBytes t u ∧ Slots c p u ∧
    loadWord p u (c.frame) = 0 ∧
    loadWord p u (c.frame+8) = 48 ∧
    loadWord p u (c.frame+16) = 48 ∧
    loadWord p u (c.frame+24) = 0 ∧
    loadWord p u (c.frame+32) = 0 ∧
    loadWord p u (c.frame+40) = word c.a.q.id.length := by
  have d0 := Delta.refl p c.stackBytes t
  have d1 := Delta.word e d0 (a:=c.frame) (.inl (.inl rfl))
    (fun i hi => Or.inl (e.inFrame _ (.inl rfl) i hi)) (0)
  have d2 := Delta.word e d1 (a:=c.frame+8) (.inl (.inr (.inl rfl)))
    (fun i hi => Or.inl (e.inFrame _ (.inr (.inl rfl)) i hi)) (48)
  have d3 := Delta.word e d2 (a:=c.frame+16) (.inl (.inr (.inr (.inl rfl))))
    (fun i hi => Or.inl (e.inFrame _ (.inr (.inr (.inl rfl))) i hi)) (48)
  have d4 := Delta.word e d3 (a:=c.frame+24) (.inl (.inr (.inr (.inr (.inl rfl)))))
    (fun i hi => Or.inl (e.inFrame _ (.inr (.inr (.inr (.inl rfl)))) i hi)) (0)
  have d5 := Delta.word e d4 (a:=c.frame+32) (.inl (.inr (.inr (.inr (.inr (.inl rfl))))))
    (fun i hi => Or.inl (e.inFrame _ (.inr (.inr (.inr (.inr (.inl rfl))))) i hi)) (0)
  have d6 := Delta.word e d5 (a:=c.frame+40) (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
    (fun i hi => Or.inl (e.inFrame _ (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) i hi)) (word c.a.q.id.length)
  refine ⟨d6.same mem,⟨?_ ,?_ ,?_ ,?_ ,?_ ⟩,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  all_goals rw [sameRead p mem]
  · rw [loadStore (t:=(storeWord p (storeWord p (storeWord p (storeWord p (storeWord p t (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0)) (c.frame+32) (0))) (x:=c.frame+40) (y:=c.frame+88) e (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (t:=(storeWord p (storeWord p (storeWord p (storeWord p t (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0))) (x:=c.frame+32) (y:=c.frame+88) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (t:=(storeWord p (storeWord p (storeWord p t (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48))) (x:=c.frame+24) (y:=c.frame+88) e (.inl (.inr (.inr (.inr (.inl rfl))))) (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (t:=(storeWord p (storeWord p t (c.frame) (0)) (c.frame+8) (48))) (x:=c.frame+16) (y:=c.frame+88) e (.inl (.inr (.inr (.inl rfl)))) (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (t:=(storeWord p t (c.frame) (0))) (x:=c.frame+8) (y:=c.frame+88) e (.inl (.inr (.inl rfl))) (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (t:=t) (x:=c.frame) (y:=c.frame+88) e (.inl (.inl rfl)) (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    exact slots.link
  · rw [loadStore (t:=(storeWord p (storeWord p (storeWord p (storeWord p (storeWord p t (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0)) (c.frame+32) (0))) (x:=c.frame+40) (y:=c.frame+48) e (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (t:=(storeWord p (storeWord p (storeWord p (storeWord p t (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0))) (x:=c.frame+32) (y:=c.frame+48) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (t:=(storeWord p (storeWord p (storeWord p t (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48))) (x:=c.frame+24) (y:=c.frame+48) e (.inl (.inr (.inr (.inr (.inl rfl))))) (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (t:=(storeWord p (storeWord p t (c.frame) (0)) (c.frame+8) (48))) (x:=c.frame+16) (y:=c.frame+48) e (.inl (.inr (.inr (.inl rfl)))) (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (t:=(storeWord p t (c.frame) (0))) (x:=c.frame+8) (y:=c.frame+48) e (.inl (.inr (.inl rfl))) (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (t:=t) (x:=c.frame) (y:=c.frame+48) e (.inl (.inl rfl)) (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    exact slots.state
  · rw [loadStore (t:=(storeWord p (storeWord p (storeWord p (storeWord p (storeWord p t (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0)) (c.frame+32) (0))) (x:=c.frame+40) (y:=c.frame+56) e (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (t:=(storeWord p (storeWord p (storeWord p (storeWord p t (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0))) (x:=c.frame+32) (y:=c.frame+56) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (t:=(storeWord p (storeWord p (storeWord p t (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48))) (x:=c.frame+24) (y:=c.frame+56) e (.inl (.inr (.inr (.inr (.inl rfl))))) (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (t:=(storeWord p (storeWord p t (c.frame) (0)) (c.frame+8) (48))) (x:=c.frame+16) (y:=c.frame+56) e (.inl (.inr (.inr (.inl rfl)))) (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (t:=(storeWord p t (c.frame) (0))) (x:=c.frame+8) (y:=c.frame+56) e (.inl (.inr (.inl rfl))) (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (t:=t) (x:=c.frame) (y:=c.frame+56) e (.inl (.inl rfl)) (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    exact slots.request
  · rw [loadStore (t:=(storeWord p (storeWord p (storeWord p (storeWord p (storeWord p t (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0)) (c.frame+32) (0))) (x:=c.frame+40) (y:=c.frame+64) e (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (t:=(storeWord p (storeWord p (storeWord p (storeWord p t (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0))) (x:=c.frame+32) (y:=c.frame+64) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (t:=(storeWord p (storeWord p (storeWord p t (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48))) (x:=c.frame+24) (y:=c.frame+64) e (.inl (.inr (.inr (.inr (.inl rfl))))) (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (t:=(storeWord p (storeWord p t (c.frame) (0)) (c.frame+8) (48))) (x:=c.frame+16) (y:=c.frame+64) e (.inl (.inr (.inr (.inl rfl)))) (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (t:=(storeWord p t (c.frame) (0))) (x:=c.frame+8) (y:=c.frame+64) e (.inl (.inr (.inl rfl))) (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (t:=t) (x:=c.frame) (y:=c.frame+64) e (.inl (.inl rfl)) (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    exact slots.actions
  · rw [loadStore (t:=(storeWord p (storeWord p (storeWord p (storeWord p (storeWord p t (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0)) (c.frame+32) (0))) (x:=c.frame+40) (y:=c.frame+72) e (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (t:=(storeWord p (storeWord p (storeWord p (storeWord p t (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0))) (x:=c.frame+32) (y:=c.frame+72) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (t:=(storeWord p (storeWord p (storeWord p t (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48))) (x:=c.frame+24) (y:=c.frame+72) e (.inl (.inr (.inr (.inr (.inl rfl))))) (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (t:=(storeWord p (storeWord p t (c.frame) (0)) (c.frame+8) (48))) (x:=c.frame+16) (y:=c.frame+72) e (.inl (.inr (.inr (.inl rfl)))) (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (t:=(storeWord p t (c.frame) (0))) (x:=c.frame+8) (y:=c.frame+72) e (.inl (.inr (.inl rfl))) (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (t:=t) (x:=c.frame) (y:=c.frame+72) e (.inl (.inl rfl)) (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    exact slots.peer
  · rw [loadStore (t:=(storeWord p (storeWord p (storeWord p (storeWord p (storeWord p t (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0)) (c.frame+32) (0))) (x:=c.frame+40) (y:=c.frame) e (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (canRead (.inl (.inl rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (t:=(storeWord p (storeWord p (storeWord p (storeWord p t (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0))) (x:=c.frame+32) (y:=c.frame) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (canRead (.inl (.inl rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (t:=(storeWord p (storeWord p (storeWord p t (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48))) (x:=c.frame+24) (y:=c.frame) e (.inl (.inr (.inr (.inr (.inl rfl))))) (canRead (.inl (.inl rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (t:=(storeWord p (storeWord p t (c.frame) (0)) (c.frame+8) (48))) (x:=c.frame+16) (y:=c.frame) e (.inl (.inr (.inr (.inl rfl)))) (canRead (.inl (.inl rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (t:=(storeWord p t (c.frame) (0))) (x:=c.frame+8) (y:=c.frame) e (.inl (.inr (.inl rfl))) (canRead (.inl (.inl rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (t:=t) (x:=c.frame) (y:=c.frame) e (.inl (.inl rfl)) (canRead (.inl (.inl rfl))),writeView,if_pos rfl]
  · rw [loadStore (t:=(storeWord p (storeWord p (storeWord p (storeWord p (storeWord p t (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0)) (c.frame+32) (0))) (x:=c.frame+40) (y:=c.frame+8) e (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (canRead (.inl (.inr (.inl rfl)))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (t:=(storeWord p (storeWord p (storeWord p (storeWord p t (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0))) (x:=c.frame+32) (y:=c.frame+8) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (canRead (.inl (.inr (.inl rfl)))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (t:=(storeWord p (storeWord p (storeWord p t (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48))) (x:=c.frame+24) (y:=c.frame+8) e (.inl (.inr (.inr (.inr (.inl rfl))))) (canRead (.inl (.inr (.inl rfl)))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (t:=(storeWord p (storeWord p t (c.frame) (0)) (c.frame+8) (48))) (x:=c.frame+16) (y:=c.frame+8) e (.inl (.inr (.inr (.inl rfl)))) (canRead (.inl (.inr (.inl rfl)))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (t:=(storeWord p t (c.frame) (0))) (x:=c.frame+8) (y:=c.frame+8) e (.inl (.inr (.inl rfl))) (canRead (.inl (.inr (.inl rfl)))),writeView,if_pos rfl]
  · rw [loadStore (t:=(storeWord p (storeWord p (storeWord p (storeWord p (storeWord p t (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0)) (c.frame+32) (0))) (x:=c.frame+40) (y:=c.frame+16) e (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (canRead (.inl (.inr (.inr (.inl rfl))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (t:=(storeWord p (storeWord p (storeWord p (storeWord p t (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0))) (x:=c.frame+32) (y:=c.frame+16) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (canRead (.inl (.inr (.inr (.inl rfl))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (t:=(storeWord p (storeWord p (storeWord p t (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48))) (x:=c.frame+24) (y:=c.frame+16) e (.inl (.inr (.inr (.inr (.inl rfl))))) (canRead (.inl (.inr (.inr (.inl rfl))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (t:=(storeWord p (storeWord p t (c.frame) (0)) (c.frame+8) (48))) (x:=c.frame+16) (y:=c.frame+16) e (.inl (.inr (.inr (.inl rfl)))) (canRead (.inl (.inr (.inr (.inl rfl))))),writeView,if_pos rfl]
  · rw [loadStore (t:=(storeWord p (storeWord p (storeWord p (storeWord p (storeWord p t (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0)) (c.frame+32) (0))) (x:=c.frame+40) (y:=c.frame+24) e (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (canRead (.inl (.inr (.inr (.inr (.inl rfl)))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (t:=(storeWord p (storeWord p (storeWord p (storeWord p t (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0))) (x:=c.frame+32) (y:=c.frame+24) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (canRead (.inl (.inr (.inr (.inr (.inl rfl)))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (t:=(storeWord p (storeWord p (storeWord p t (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48))) (x:=c.frame+24) (y:=c.frame+24) e (.inl (.inr (.inr (.inr (.inl rfl))))) (canRead (.inl (.inr (.inr (.inr (.inl rfl)))))),writeView,if_pos rfl]
  · rw [loadStore (t:=(storeWord p (storeWord p (storeWord p (storeWord p (storeWord p t (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0)) (c.frame+32) (0))) (x:=c.frame+40) (y:=c.frame+32) e (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (canRead (.inl (.inr (.inr (.inr (.inr (.inl rfl))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (t:=(storeWord p (storeWord p (storeWord p (storeWord p t (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0))) (x:=c.frame+32) (y:=c.frame+32) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (canRead (.inl (.inr (.inr (.inr (.inr (.inl rfl))))))),writeView,if_pos rfl]
  · rw [loadStore (t:=(storeWord p (storeWord p (storeWord p (storeWord p (storeWord p t (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0)) (c.frame+32) (0))) (x:=c.frame+40) (y:=c.frame+40) e (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))),writeView,if_pos rfl]

end Libp2p.PeerDown.RISCV64
