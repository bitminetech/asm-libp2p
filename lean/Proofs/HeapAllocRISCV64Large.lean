import Proofs.HeapAllocRISCV64Frame
noncomputable section
namespace Libp2p.HeapAlloc.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 5500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


variable {k j pos : Nat}

theorem runLarge (e : Boundary c p s)
    (h : Sizing c p s t (c.q.top+1)) :
    ∃ u, Segment c.base c.caller t (record c (.tooLarge)) u ∧ Done c p s u ∧
      u.mem = (applyEdits (storeWord p) c.state c.output t (edits c.q (.tooLarge))).mem := by
  let t0 := t
  have l0 := h.live
  have ex5 := branch5 e l0 h.cap h.width
  have test5 : ((word c.q.capacity).toNat < (word (2^(c.q.top+1))).toNat) := pastCapacity e.valid
  dsimp only at ex5
  erw [if_pos test5] at ex5
  let t1 := redirect c.base 5 52 t0
  obtain ⟨h5,l1⟩ := l0.taken (j:=52) e ex5
  have edge5 : Recorded c (event c.base 5) t0 t1 := h5.recorded rfl
  have at1_12 : t1.regs.get? .x12 = some (c.output) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact h.dst
  have eq52 : (c.output) + 0#64 = c.output := by rw [BitVec.add_zero]
  let t2 := storeAdvanced p c.base 52 t1 (c.output) (0#64)
  obtain ⟨h52,l2⟩ := l1.store (j:=53) (ptr:=(c.output)) (a:=c.output) (word:=(0#64))
    e (.Regidx 0) (.Regidx 12) 0 rfl (.inl rfl) e.outputAligned eq52
    (reg12 _ _ ((prepare_read (by decide)).trans at1_12)) rfl rfl
  have edge52 : Recorded c (event c.base 52 (some (c.output,8))) t1 t2 := by
    apply h52.recorded
    change event c.base 52 ((t1.regs.get? .x12).map (fun x => (x + 0#64,8))) = _
    rw [at1_12,Option.map_some,eq52]
  obtain ⟨u,tail,st,pc,status,m⟩ := success53 e (m:=(storeWord p t (c.output) (0#64))) l2 rfl
  exact ⟨u,edge5 (edge52 (tail)),⟨st,pc,status,((afterOut e 0).intact.same (storeEq h.mem _ _ p)).same m⟩,m⟩

end Libp2p.HeapAlloc.RISCV64
