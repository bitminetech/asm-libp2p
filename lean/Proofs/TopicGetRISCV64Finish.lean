import Proofs.TopicGetRISCV64Ready
noncomputable section
namespace Libp2p.TopicGet.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 7500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



theorem finish (e : Boundary c p s) {v : Word} {m : Machine}
    (d : Output c p s t v) (mem : t.mem = m.mem) :
    ∃ u, Segment c.base c.caller t (finishTrace c) u ∧
      Final c p s u 0 (storeWord p m c.out v) := by
  let t0 := t
  have l0 := d.live
  have ok27 : c.writable (c.out) := .inl rfl
  let t1 := storeAdvanced p c.base 27 t0 (c.out) (v)
  obtain ⟨h27,l1⟩ := l0.store (j:=28) (ptr:=c.out) (a:=c.out) (word:=v) e
    (.Regidx 17) (.Regidx 12) 0 rfl ok27 (e.alignedWrite _ ok27) (BitVec.add_zero _)
    (reg12 _ _ ((prepare_read (by decide)).trans d.out)) (reg17 _ _ ((prepare_read (by decide)).trans d.idx)) rfl
  have edge27 : Recorded c (event c.base 27 (some (c.out,8))) t0 t1 := by
    apply h27.recorded
    change event c.base 27 ((t0.regs.get? .x12).map (fun x => (x + (0#64),8))) = _
    rw [d.out];simp only [Option.map_some,BitVec.add_zero]
  obtain ⟨u,steps,post⟩ := success e (m := storeWord p m c.out v) l1 (storeEq mem c.out v p)
  exact ⟨u,edge27 steps,post⟩

end Libp2p.TopicGet.RISCV64
