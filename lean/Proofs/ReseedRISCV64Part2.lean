import Proofs.ReseedRISCV64Save

noncomputable section
namespace Libp2p.Reseed.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open LeanRV64D LeanRV64D.Functions
open VarintLength.RISCV64 (Encoding Site)
open MplexHeader.RISCV64 (jumpOffset jumpWord)

variable {b : Addr} {d : Relocation} {s t : CPU} {m n : Machine}
set_option maxRecDepth 16000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

theorem pack18 (e : Entry b d s m) (h : Progress b d s m t n 18 8 (s.reg 10) (item s 7)) :
    ∃ u a, Progress b d s m u a 19 8 (s.reg 10) (item s 8) := by
  have st := h.stable e (by decide)
  obtain ⟨a,f⟩ := fetch_step e (text e st) (e.board.of_system h.steps.system)
    (h.steps.view e.view) 18 (by decide) h.pc (by
      change [Access.read (t.reg 10+8) .double] = _
      rw [h.input]; rfl) (by
      intro acc ha
      change acc ∈ [Access.read (s.reg 10 + 8) .double] at ha
      obtain rfl := List.mem_singleton.mp ha
      exact inputRead e st 8 (by decide) (by decide))
  have val : t.mem.read64 (s.reg 10+8) = item s 8 :=
    st.value e.valid.entropy e.valid.stackEntropy 8 (by change 8+8 ≤ 32; decide)
  have eff : retire d 18 t = (t.advance 4).put 5 (t.mem.read64 (t.reg 10+8)) := rfl
  refine ⟨_,a,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_⟩
  · have pc : t.pc = b + word 50 := h.pc
    change (retire d 18 t).pc = b + word 54
    simp only [eff,pc_put,pc_write,pc_advance,pc,BitVec.add_assoc]
    rfl
  · rw [eff]; apply preservePut _ _ _ _ _ (by decide) h.kept
  · simpa [eff] using h.stack
  · simpa [eff] using h.key
  · simpa [eff] using h.input
  · simpa [eff] using ((congrArg (fun p => t.mem.read64 (p+8)) h.input).trans val)
  · rw [eff,memory_put,memory_advance]; exact h.mem

theorem pack19 (e : Entry b d s m) (h : Progress b d s m t n 19 8 (s.reg 10) (item s 8)) :
    ∃ u a, Progress b d s m u a 20 9 (s.reg 10) (item s 8) := by
  have st := h.stable e (by decide)
  obtain ⟨a,f⟩ := fetch_step e (text e st) (e.board.of_system h.steps.system)
    (h.steps.view e.view) 19 (by decide) h.pc (by
      change [Access.write (t.reg 2+64) .double] = _
      rw [h.stack]; rfl) (by
      intro acc ha
      change acc ∈ [Access.write ((buffers b d s).pack + 64) .double] at ha
      obtain rfl := List.mem_singleton.mp ha
      exact localWrite e st 64 (by decide) (by decide))
  have eff : retire d 19 t = (t.advance 2).write (t.mem.write64 (t.reg 2+64) (t.reg 5)) := rfl
  refine ⟨_,a,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_⟩
  · have pc : t.pc = b + word 54 := h.pc
    change (retire d 19 t).pc = b + word 56
    simp only [eff,pc_put,pc_write,pc_advance,pc,BitVec.add_assoc]
    rfl
  · rw [eff]; exact h.kept
  · simpa [eff] using h.stack
  · simpa [eff] using h.key
  · simpa [eff] using h.input
  · simpa [eff] using h.tmpVal
  · rw [eff,memory_write,h.mem,h.stack,h.tmpVal]; rfl

theorem pack20 (e : Entry b d s m) (h : Progress b d s m t n 20 9 (s.reg 10) (item s 8)) :
    ∃ u a, Progress b d s m u a 21 9 (s.reg 10) (item s 9) := by
  have st := h.stable e (by decide)
  obtain ⟨a,f⟩ := fetch_step e (text e st) (e.board.of_system h.steps.system)
    (h.steps.view e.view) 20 (by decide) h.pc (by
      change [Access.read (t.reg 10+16) .double] = _
      rw [h.input]; rfl) (by
      intro acc ha
      change acc ∈ [Access.read (s.reg 10 + 16) .double] at ha
      obtain rfl := List.mem_singleton.mp ha
      exact inputRead e st 16 (by decide) (by decide))
  have val : t.mem.read64 (s.reg 10+16) = item s 9 :=
    st.value e.valid.entropy e.valid.stackEntropy 16 (by change 16+8 ≤ 32; decide)
  have eff : retire d 20 t = (t.advance 4).put 5 (t.mem.read64 (t.reg 10+16)) := rfl
  refine ⟨_,a,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_⟩
  · have pc : t.pc = b + word 56 := h.pc
    change (retire d 20 t).pc = b + word 60
    simp only [eff,pc_put,pc_write,pc_advance,pc,BitVec.add_assoc]
    rfl
  · rw [eff]; apply preservePut _ _ _ _ _ (by decide) h.kept
  · simpa [eff] using h.stack
  · simpa [eff] using h.key
  · simpa [eff] using h.input
  · simpa [eff] using ((congrArg (fun p => t.mem.read64 (p+16)) h.input).trans val)
  · rw [eff,memory_put,memory_advance]; exact h.mem

theorem pack21 (e : Entry b d s m) (h : Progress b d s m t n 21 9 (s.reg 10) (item s 9)) :
    ∃ u a, Progress b d s m u a 22 10 (s.reg 10) (item s 9) := by
  have st := h.stable e (by decide)
  obtain ⟨a,f⟩ := fetch_step e (text e st) (e.board.of_system h.steps.system)
    (h.steps.view e.view) 21 (by decide) h.pc (by
      change [Access.write (t.reg 2+72) .double] = _
      rw [h.stack]; rfl) (by
      intro acc ha
      change acc ∈ [Access.write ((buffers b d s).pack + 72) .double] at ha
      obtain rfl := List.mem_singleton.mp ha
      exact localWrite e st 72 (by decide) (by decide))
  have eff : retire d 21 t = (t.advance 2).write (t.mem.write64 (t.reg 2+72) (t.reg 5)) := rfl
  refine ⟨_,a,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_⟩
  · have pc : t.pc = b + word 60 := h.pc
    change (retire d 21 t).pc = b + word 62
    simp only [eff,pc_put,pc_write,pc_advance,pc,BitVec.add_assoc]
    rfl
  · rw [eff]; exact h.kept
  · simpa [eff] using h.stack
  · simpa [eff] using h.key
  · simpa [eff] using h.input
  · simpa [eff] using h.tmpVal
  · rw [eff,memory_write,h.mem,h.stack,h.tmpVal]; rfl

theorem pack22 (e : Entry b d s m) (h : Progress b d s m t n 22 10 (s.reg 10) (item s 9)) :
    ∃ u a, Progress b d s m u a 23 10 (s.reg 10) (item s 10) := by
  have st := h.stable e (by decide)
  obtain ⟨a,f⟩ := fetch_step e (text e st) (e.board.of_system h.steps.system)
    (h.steps.view e.view) 22 (by decide) h.pc (by
      change [Access.read (t.reg 10+24) .double] = _
      rw [h.input]; rfl) (by
      intro acc ha
      change acc ∈ [Access.read (s.reg 10 + 24) .double] at ha
      obtain rfl := List.mem_singleton.mp ha
      exact inputRead e st 24 (by decide) (by decide))
  have val : t.mem.read64 (s.reg 10+24) = item s 10 :=
    st.value e.valid.entropy e.valid.stackEntropy 24 (by change 24+8 ≤ 32; decide)
  have eff : retire d 22 t = (t.advance 4).put 5 (t.mem.read64 (t.reg 10+24)) := rfl
  refine ⟨_,a,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_⟩
  · have pc : t.pc = b + word 62 := h.pc
    change (retire d 22 t).pc = b + word 66
    simp only [eff,pc_put,pc_write,pc_advance,pc,BitVec.add_assoc]
    rfl
  · rw [eff]; apply preservePut _ _ _ _ _ (by decide) h.kept
  · simpa [eff] using h.stack
  · simpa [eff] using h.key
  · simpa [eff] using h.input
  · simpa [eff] using ((congrArg (fun p => t.mem.read64 (p+24)) h.input).trans val)
  · rw [eff,memory_put,memory_advance]; exact h.mem

theorem pack23 (e : Entry b d s m) (h : Progress b d s m t n 23 10 (s.reg 10) (item s 10)) :
    ∃ u a, Progress b d s m u a 24 11 (s.reg 10) (item s 10) := by
  have st := h.stable e (by decide)
  obtain ⟨a,f⟩ := fetch_step e (text e st) (e.board.of_system h.steps.system)
    (h.steps.view e.view) 23 (by decide) h.pc (by
      change [Access.write (t.reg 2+80) .double] = _
      rw [h.stack]; rfl) (by
      intro acc ha
      change acc ∈ [Access.write ((buffers b d s).pack + 80) .double] at ha
      obtain rfl := List.mem_singleton.mp ha
      exact localWrite e st 80 (by decide) (by decide))
  have eff : retire d 23 t = (t.advance 2).write (t.mem.write64 (t.reg 2+80) (t.reg 5)) := rfl
  refine ⟨_,a,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_⟩
  · have pc : t.pc = b + word 66 := h.pc
    change (retire d 23 t).pc = b + word 68
    simp only [eff,pc_put,pc_write,pc_advance,pc,BitVec.add_assoc]
    rfl
  · rw [eff]; exact h.kept
  · simpa [eff] using h.stack
  · simpa [eff] using h.key
  · simpa [eff] using h.input
  · simpa [eff] using h.tmpVal
  · rw [eff,memory_write,h.mem,h.stack,h.tmpVal]; rfl

theorem pack24 (e : Entry b d s m) (h : Progress b d s m t n 24 11 (s.reg 10) (item s 10)) :
    ∃ u a, Progress b d s m u a 25 11 (buffers b d s).pack (item s 10) := by
  have st := h.stable e (by decide)
  obtain ⟨a,f⟩ := fetch_step e (text e st) (e.board.of_system h.steps.system)
    (h.steps.view e.view) 24 (by decide) h.pc rfl (by intro _ h; cases h)
  have eff : retire d 24 t = (t.advance 2).put 10 (t.reg 0 + t.reg 2) := rfl
  refine ⟨_,a,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_⟩
  · have pc : t.pc = b + word 68 := h.pc
    change (retire d 24 t).pc = b + word 70
    simp only [eff,pc_put,pc_write,pc_advance,pc,BitVec.add_assoc]
    rfl
  · rw [eff]; apply preservePut _ _ _ _ _ (by decide) h.kept
  · simpa [eff] using h.stack
  · simpa [eff] using h.key
  · simp [eff]; change t.reg 0 + t.reg 2 = _; rw [reg_zero]; exact (BitVec.zero_add _).trans h.stack
  · simpa [eff] using h.tmpVal
  · rw [eff,memory_put,memory_advance]; exact h.mem


end Libp2p.Reseed.RISCV64
