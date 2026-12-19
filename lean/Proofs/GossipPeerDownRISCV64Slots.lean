import Proofs.GossipPeerDownRISCV64View
import Proofs.GossipPeerDownRISCV64Enter
noncomputable section
namespace Libp2p.GossipPeerDown.RISCV64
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




structure Slots (c : Call) (p : Mapping) (m : Machine) (cell topic count : Word) : Prop where
  link : loadWord p m (c.frame+56) = c.caller
  time : loadWord p m (c.frame+8) = c.a.time
  cfg : loadWord p m (c.frame+16) = c.a.scoring
  left : loadWord p m (c.frame+24) = count
  cellAt : loadWord p m (c.frame+32) = cell
  topicAt : loadWord p m (c.frame+40) = topic

theorem initial (e : Boundary c p s) (mem : t.mem = (spills c p s).mem) :
    Slots c p t c.a.cell c.a.topic (word c.a.q.rows.length) := by
  constructor
  all_goals rw [sameRead p mem,spills,saved]
  · rw [loadStore (x:=c.frame+40) (y:=c.frame+56) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (canRead (.inl (.inr (.inr (.inr (.inr (.inr rfl))))))),writeView,if_neg (by bv_omega)]
    rw [loadStore (x:=c.frame+32) (y:=c.frame+56) e (.inl (.inr (.inr (.inr (.inl rfl))))) (canRead (.inl (.inr (.inr (.inr (.inr (.inr rfl))))))),writeView,if_neg (by bv_omega)]
    rw [loadStore (x:=c.frame+24) (y:=c.frame+56) e (.inl (.inr (.inr (.inl rfl)))) (canRead (.inl (.inr (.inr (.inr (.inr (.inr rfl))))))),writeView,if_neg (by bv_omega)]
    rw [loadStore (x:=c.frame+16) (y:=c.frame+56) e (.inl (.inr (.inl rfl))) (canRead (.inl (.inr (.inr (.inr (.inr (.inr rfl))))))),writeView,if_neg (by bv_omega)]
    rw [loadStore (x:=c.frame+8) (y:=c.frame+56) e (.inl (.inl rfl)) (canRead (.inl (.inr (.inr (.inr (.inr (.inr rfl))))))),writeView,if_neg (by bv_omega)]
    rw [loadStore (x:=c.frame+56) (y:=c.frame+56) e (.inl (.inr (.inr (.inr (.inr (.inr rfl)))))) (canRead (.inl (.inr (.inr (.inr (.inr (.inr rfl))))))),writeView,if_pos rfl]
  · rw [loadStore (x:=c.frame+40) (y:=c.frame+8) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (canRead (.inl (.inl rfl))),writeView,if_neg (by bv_omega)]
    rw [loadStore (x:=c.frame+32) (y:=c.frame+8) e (.inl (.inr (.inr (.inr (.inl rfl))))) (canRead (.inl (.inl rfl))),writeView,if_neg (by bv_omega)]
    rw [loadStore (x:=c.frame+24) (y:=c.frame+8) e (.inl (.inr (.inr (.inl rfl)))) (canRead (.inl (.inl rfl))),writeView,if_neg (by bv_omega)]
    rw [loadStore (x:=c.frame+16) (y:=c.frame+8) e (.inl (.inr (.inl rfl))) (canRead (.inl (.inl rfl))),writeView,if_neg (by bv_omega)]
    rw [loadStore (x:=c.frame+8) (y:=c.frame+8) e (.inl (.inl rfl)) (canRead (.inl (.inl rfl))),writeView,if_pos rfl]
  · rw [loadStore (x:=c.frame+40) (y:=c.frame+16) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (canRead (.inl (.inr (.inl rfl)))),writeView,if_neg (by bv_omega)]
    rw [loadStore (x:=c.frame+32) (y:=c.frame+16) e (.inl (.inr (.inr (.inr (.inl rfl))))) (canRead (.inl (.inr (.inl rfl)))),writeView,if_neg (by bv_omega)]
    rw [loadStore (x:=c.frame+24) (y:=c.frame+16) e (.inl (.inr (.inr (.inl rfl)))) (canRead (.inl (.inr (.inl rfl)))),writeView,if_neg (by bv_omega)]
    rw [loadStore (x:=c.frame+16) (y:=c.frame+16) e (.inl (.inr (.inl rfl))) (canRead (.inl (.inr (.inl rfl)))),writeView,if_pos rfl]
  · rw [loadStore (x:=c.frame+40) (y:=c.frame+24) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (canRead (.inl (.inr (.inr (.inl rfl))))),writeView,if_neg (by bv_omega)]
    rw [loadStore (x:=c.frame+32) (y:=c.frame+24) e (.inl (.inr (.inr (.inr (.inl rfl))))) (canRead (.inl (.inr (.inr (.inl rfl))))),writeView,if_neg (by bv_omega)]
    rw [loadStore (x:=c.frame+24) (y:=c.frame+24) e (.inl (.inr (.inr (.inl rfl)))) (canRead (.inl (.inr (.inr (.inl rfl))))),writeView,if_pos rfl]
  · rw [loadStore (x:=c.frame+40) (y:=c.frame+32) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (canRead (.inl (.inr (.inr (.inr (.inl rfl)))))),writeView,if_neg (by bv_omega)]
    rw [loadStore (x:=c.frame+32) (y:=c.frame+32) e (.inl (.inr (.inr (.inr (.inl rfl))))) (canRead (.inl (.inr (.inr (.inr (.inl rfl)))))),writeView,if_pos rfl]
  · rw [loadStore (x:=c.frame+40) (y:=c.frame+40) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (canRead (.inl (.inr (.inr (.inr (.inr (.inl rfl))))))),writeView,if_pos rfl]

end Libp2p.GossipPeerDown.RISCV64
