import Proofs.StreamProposeRISCV64App
import Proofs.StreamProposeRISCV64Calls
noncomputable section
namespace Libp2p.StreamPropose.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

open StreamQueue (Bytes Clear)

theorem appResult (c : StreamMsProto.RISCV64.Call) (p : Mapping)
    (v : StreamMsProto.Valid c.q) (eq : t.mem = u.mem) :
    (StreamMsProto.RISCV64.result c p t).mem = (StreamMsProto.RISCV64.result c p u).mem := by
  have e : (StreamMsProto.RISCV64.spill c p t).mem = (StreamMsProto.RISCV64.spill c p u).mem :=
    storeEq (storeEq (storeEq (storeEq (storeEq eq))))
  have f : (StreamMsProto.RISCV64.encoded c p t).mem = (StreamMsProto.RISCV64.encoded c p u).mem := by
    unfold StreamMsProto.RISCV64.encoded MsProtoPut.RISCV64.expected
    rw [←MsProtoPut.layout_eq _ _ _ v.slice,←MsProtoPut.layout_eq _ _ _ v.slice]
    unfold MsProtoPut.layout
    apply StreamMsProto.RISCV64.fillEq
    apply storeEq
    split
    · exact MsProtoPut.RISCV64.byte_congr e
    · exact MsProtoPut.RISCV64.byte_congr (MsProtoPut.RISCV64.byte_congr e)
  exact StreamMsProto.RISCV64.resultEq c.queue p (show (StreamMsProto.RISCV64.packed c p t).mem =
    (StreamMsProto.RISCV64.packed c p u).mem from storeEq (storeEq (storeEq f)))

theorem gossipResult (c : StreamMsOut.RISCV64.Call) (p : Mapping)
    (v : StreamMsOut.Valid c.q) (eq : t.mem = u.mem) :
    (StreamMsOut.RISCV64.result c p t).mem = (StreamMsOut.RISCV64.result c p u).mem := by
  have e : (StreamMsOut.RISCV64.spill c p t).mem = (StreamMsOut.RISCV64.spill c p u).mem :=
    storeEq (storeEq (storeEq (storeEq (storeEq eq))))
  have f : (StreamMsOut.RISCV64.encoded c p t).mem = (StreamMsOut.RISCV64.encoded c p u).mem := by
    unfold StreamMsOut.RISCV64.encoded MsPut.RISCV64.expected
    rw [←MsPut.layout_eq _ _ _ v.slice,←MsPut.layout_eq _ _ _ v.slice]
    unfold MsPut.layout
    apply StreamMsOut.RISCV64.fillEq
    apply storeEq
    split
    · exact MsPut.RISCV64.byte_congr e
    · exact MsPut.RISCV64.byte_congr (MsPut.RISCV64.byte_congr e)
  exact StreamMsOut.RISCV64.resultEq c.queue p (show (StreamMsOut.RISCV64.packed c p t).mem =
    (StreamMsOut.RISCV64.packed c p u).mem from storeEq (storeEq (storeEq f)))
end Libp2p.StreamPropose.RISCV64
