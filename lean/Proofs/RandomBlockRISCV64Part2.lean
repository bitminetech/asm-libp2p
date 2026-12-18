import Proofs.RandomBlockRISCV64Save

noncomputable section
namespace Libp2p.RandomBlock.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open LeanRV64D LeanRV64D.Functions
open VarintLength.RISCV64 (Encoding Site)
open MplexHeader.RISCV64 (jumpOffset jumpWord)

variable {b : Addr} {d : Relocation} {s t : CPU} {m n : Machine}
set_option maxRecDepth 16000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

theorem pack18 (e : Entry b d s m) (h : Progress b d s m t n 18 8 (s.reg 10) (item s 7)) :
    ∃ u a, Progress b d s m u a 19 8 (s.reg 10) (item s 7 + 1) := by
  have st := h.stable e (by decide)
  obtain ⟨a,f⟩ := fetch_step e (text e st.rest) (e.board.of_system h.steps.system)
    (h.steps.view e.view) 18 (by decide) h.pc rfl (by intro _ h; cases h)
  have eff : retire d 18 t = (t.advance 2).put 5 (t.reg 5 + 1) := rfl
  refine ⟨_,a,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_⟩
  · have pc : t.pc = b + word 50 := h.pc
    change (retire d 18 t).pc = b + word 52
    simp only [eff,pc_put,pc_write,pc_advance,pc,BitVec.add_assoc]
    rfl
  · rw [eff]; apply preservePut _ _ _ _ _ (by decide) h.kept
  · simpa [eff] using h.stack
  · simpa [eff] using h.dst
  · simpa [eff] using h.input
  · rw [eff,reg_put,h.tmpVal]; rfl
  · rw [eff,memory_put,memory_advance]; exact h.mem

theorem pack19 (e : Entry b d s m) (h : Progress b d s m t n 19 8 (s.reg 10) (item s 7 + 1)) :
    ∃ u a, Progress b d s m u a 20 9 (s.reg 10) (item s 7 + 1) := by
  have st := h.stable e (by decide)
  obtain ⟨a,f⟩ := fetch_step e (text e st.rest) (e.board.of_system h.steps.system)
    (h.steps.view e.view) 19 (by decide) h.pc (by
      change [Access.write (t.reg 10+32) .double] = _
      rw [h.input]; rfl) (by
      intro acc ha
      change acc ∈ [Access.write (s.reg 10 + 32) .double] at ha
      obtain rfl := List.mem_singleton.mp ha
      exact commitWrite e st)
  have eff : retire d 19 t = (t.advance 4).write (t.mem.write64 (t.reg 10+32) (t.reg 5)) := rfl
  refine ⟨_,a,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_⟩
  · have pc : t.pc = b + word 52 := h.pc
    change (retire d 19 t).pc = b + word 56
    simp only [eff,pc_put,pc_write,pc_advance,pc,BitVec.add_assoc]
    rfl
  · rw [eff]; exact h.kept
  · simpa [eff] using h.stack
  · simpa [eff] using h.dst
  · simpa [eff] using h.input
  · simpa [eff] using h.tmpVal
  · rw [eff,memory_write,h.mem,h.input,h.tmpVal]; rfl

theorem pack20 (e : Entry b d s m) (h : Progress b d s m t n 20 9 (s.reg 10) (item s 7 + 1)) :
    ∃ u a, Progress b d s m u a 21 9 (buffers b d s).pack (item s 7 + 1) := by
  have st := h.changed e (by decide)
  obtain ⟨a,f⟩ := fetch_step e (text e st) (e.board.of_system h.steps.system)
    (h.steps.view e.view) 20 (by decide) h.pc rfl (by intro _ h; cases h)
  have eff : retire d 20 t = (t.advance 2).put 10 (t.reg 0 + t.reg 2) := rfl
  refine ⟨_,a,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_⟩
  · have pc : t.pc = b + word 56 := h.pc
    change (retire d 20 t).pc = b + word 58
    simp only [eff,pc_put,pc_write,pc_advance,pc,BitVec.add_assoc]
    rfl
  · rw [eff]; apply preservePut _ _ _ _ _ (by decide) h.kept
  · simpa [eff] using h.stack
  · simpa [eff] using h.dst
  · simp [eff]; change t.reg 0 + t.reg 2 = _; rw [reg_zero]; exact (BitVec.zero_add _).trans h.stack
  · simpa [eff] using h.tmpVal
  · rw [eff,memory_put,memory_advance]; exact h.mem


end Libp2p.RandomBlock.RISCV64
