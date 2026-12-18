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

theorem pack10 (e : Entry b d s m) (h : Progress b d s m t n 10 4 (s.reg 10) (item s 3)) :
    ∃ u a, Progress b d s m u a 11 4 (s.reg 10) (item s 4) := by
  have st := h.stable e (by decide)
  obtain ⟨a,f⟩ := fetch_step e (text e st.rest) (e.board.of_system h.steps.system)
    (h.steps.view e.view) 10 (by decide) h.pc (by
      change [Access.read (t.reg 10+8) .double] = _
      rw [h.input]; rfl) (by
      intro acc ha
      change acc ∈ [Access.read (s.reg 10 + 8) .double] at ha
      obtain rfl := List.mem_singleton.mp ha
      exact inputRead e st 8 (by decide) (by decide))
  have val : t.mem.read64 (s.reg 10+8) = item s 4 :=
    st.value e.valid.drbg e.valid.stackDrbg 8 (by change 8+8 ≤ 40; decide)
  have eff : retire d 10 t = (t.advance 4).put 5 (t.mem.read64 (t.reg 10+8)) := rfl
  refine ⟨_,a,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_⟩
  · have pc : t.pc = b + word 26 := h.pc
    change (retire d 10 t).pc = b + word 30
    simp only [eff,pc_put,pc_write,pc_advance,pc,BitVec.add_assoc]
    rfl
  · rw [eff]; apply preservePut _ _ _ _ _ (by decide) h.kept
  · simpa [eff] using h.stack
  · simpa [eff] using h.dst
  · simpa [eff] using h.input
  · simpa [eff] using ((congrArg (fun p => t.mem.read64 (p+8)) h.input).trans val)
  · rw [eff,memory_put,memory_advance]; exact h.mem

theorem pack11 (e : Entry b d s m) (h : Progress b d s m t n 11 4 (s.reg 10) (item s 4)) :
    ∃ u a, Progress b d s m u a 12 5 (s.reg 10) (item s 4) := by
  have st := h.stable e (by decide)
  obtain ⟨a,f⟩ := fetch_step e (text e st.rest) (e.board.of_system h.steps.system)
    (h.steps.view e.view) 11 (by decide) h.pc (by
      change [Access.write (t.reg 2+32) .double] = _
      rw [h.stack]; rfl) (by
      intro acc ha
      change acc ∈ [Access.write ((buffers b d s).pack + 32) .double] at ha
      obtain rfl := List.mem_singleton.mp ha
      exact localWrite e st 32 (by decide) (by decide))
  have eff : retire d 11 t = (t.advance 2).write (t.mem.write64 (t.reg 2+32) (t.reg 5)) := rfl
  refine ⟨_,a,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_⟩
  · have pc : t.pc = b + word 30 := h.pc
    change (retire d 11 t).pc = b + word 32
    simp only [eff,pc_put,pc_write,pc_advance,pc,BitVec.add_assoc]
    rfl
  · rw [eff]; exact h.kept
  · simpa [eff] using h.stack
  · simpa [eff] using h.dst
  · simpa [eff] using h.input
  · simpa [eff] using h.tmpVal
  · rw [eff,memory_write,h.mem,h.stack,h.tmpVal]; rfl

theorem pack12 (e : Entry b d s m) (h : Progress b d s m t n 12 5 (s.reg 10) (item s 4)) :
    ∃ u a, Progress b d s m u a 13 5 (s.reg 10) (item s 5) := by
  have st := h.stable e (by decide)
  obtain ⟨a,f⟩ := fetch_step e (text e st.rest) (e.board.of_system h.steps.system)
    (h.steps.view e.view) 12 (by decide) h.pc (by
      change [Access.read (t.reg 10+16) .double] = _
      rw [h.input]; rfl) (by
      intro acc ha
      change acc ∈ [Access.read (s.reg 10 + 16) .double] at ha
      obtain rfl := List.mem_singleton.mp ha
      exact inputRead e st 16 (by decide) (by decide))
  have val : t.mem.read64 (s.reg 10+16) = item s 5 :=
    st.value e.valid.drbg e.valid.stackDrbg 16 (by change 16+8 ≤ 40; decide)
  have eff : retire d 12 t = (t.advance 4).put 5 (t.mem.read64 (t.reg 10+16)) := rfl
  refine ⟨_,a,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_⟩
  · have pc : t.pc = b + word 32 := h.pc
    change (retire d 12 t).pc = b + word 36
    simp only [eff,pc_put,pc_write,pc_advance,pc,BitVec.add_assoc]
    rfl
  · rw [eff]; apply preservePut _ _ _ _ _ (by decide) h.kept
  · simpa [eff] using h.stack
  · simpa [eff] using h.dst
  · simpa [eff] using h.input
  · simpa [eff] using ((congrArg (fun p => t.mem.read64 (p+16)) h.input).trans val)
  · rw [eff,memory_put,memory_advance]; exact h.mem

theorem pack13 (e : Entry b d s m) (h : Progress b d s m t n 13 5 (s.reg 10) (item s 5)) :
    ∃ u a, Progress b d s m u a 14 6 (s.reg 10) (item s 5) := by
  have st := h.stable e (by decide)
  obtain ⟨a,f⟩ := fetch_step e (text e st.rest) (e.board.of_system h.steps.system)
    (h.steps.view e.view) 13 (by decide) h.pc (by
      change [Access.write (t.reg 2+40) .double] = _
      rw [h.stack]; rfl) (by
      intro acc ha
      change acc ∈ [Access.write ((buffers b d s).pack + 40) .double] at ha
      obtain rfl := List.mem_singleton.mp ha
      exact localWrite e st 40 (by decide) (by decide))
  have eff : retire d 13 t = (t.advance 2).write (t.mem.write64 (t.reg 2+40) (t.reg 5)) := rfl
  refine ⟨_,a,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_⟩
  · have pc : t.pc = b + word 36 := h.pc
    change (retire d 13 t).pc = b + word 38
    simp only [eff,pc_put,pc_write,pc_advance,pc,BitVec.add_assoc]
    rfl
  · rw [eff]; exact h.kept
  · simpa [eff] using h.stack
  · simpa [eff] using h.dst
  · simpa [eff] using h.input
  · simpa [eff] using h.tmpVal
  · rw [eff,memory_write,h.mem,h.stack,h.tmpVal]; rfl

theorem pack14 (e : Entry b d s m) (h : Progress b d s m t n 14 6 (s.reg 10) (item s 5)) :
    ∃ u a, Progress b d s m u a 15 6 (s.reg 10) (item s 6) := by
  have st := h.stable e (by decide)
  obtain ⟨a,f⟩ := fetch_step e (text e st.rest) (e.board.of_system h.steps.system)
    (h.steps.view e.view) 14 (by decide) h.pc (by
      change [Access.read (t.reg 10+24) .double] = _
      rw [h.input]; rfl) (by
      intro acc ha
      change acc ∈ [Access.read (s.reg 10 + 24) .double] at ha
      obtain rfl := List.mem_singleton.mp ha
      exact inputRead e st 24 (by decide) (by decide))
  have val : t.mem.read64 (s.reg 10+24) = item s 6 :=
    st.value e.valid.drbg e.valid.stackDrbg 24 (by change 24+8 ≤ 40; decide)
  have eff : retire d 14 t = (t.advance 4).put 5 (t.mem.read64 (t.reg 10+24)) := rfl
  refine ⟨_,a,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_⟩
  · have pc : t.pc = b + word 38 := h.pc
    change (retire d 14 t).pc = b + word 42
    simp only [eff,pc_put,pc_write,pc_advance,pc,BitVec.add_assoc]
    rfl
  · rw [eff]; apply preservePut _ _ _ _ _ (by decide) h.kept
  · simpa [eff] using h.stack
  · simpa [eff] using h.dst
  · simpa [eff] using h.input
  · simpa [eff] using ((congrArg (fun p => t.mem.read64 (p+24)) h.input).trans val)
  · rw [eff,memory_put,memory_advance]; exact h.mem

theorem pack15 (e : Entry b d s m) (h : Progress b d s m t n 15 6 (s.reg 10) (item s 6)) :
    ∃ u a, Progress b d s m u a 16 7 (s.reg 10) (item s 6) := by
  have st := h.stable e (by decide)
  obtain ⟨a,f⟩ := fetch_step e (text e st.rest) (e.board.of_system h.steps.system)
    (h.steps.view e.view) 15 (by decide) h.pc (by
      change [Access.write (t.reg 2+48) .double] = _
      rw [h.stack]; rfl) (by
      intro acc ha
      change acc ∈ [Access.write ((buffers b d s).pack + 48) .double] at ha
      obtain rfl := List.mem_singleton.mp ha
      exact localWrite e st 48 (by decide) (by decide))
  have eff : retire d 15 t = (t.advance 2).write (t.mem.write64 (t.reg 2+48) (t.reg 5)) := rfl
  refine ⟨_,a,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_⟩
  · have pc : t.pc = b + word 42 := h.pc
    change (retire d 15 t).pc = b + word 44
    simp only [eff,pc_put,pc_write,pc_advance,pc,BitVec.add_assoc]
    rfl
  · rw [eff]; exact h.kept
  · simpa [eff] using h.stack
  · simpa [eff] using h.dst
  · simpa [eff] using h.input
  · simpa [eff] using h.tmpVal
  · rw [eff,memory_write,h.mem,h.stack,h.tmpVal]; rfl

theorem pack16 (e : Entry b d s m) (h : Progress b d s m t n 16 7 (s.reg 10) (item s 6)) :
    ∃ u a, Progress b d s m u a 17 7 (s.reg 10) (item s 7) := by
  have st := h.stable e (by decide)
  obtain ⟨a,f⟩ := fetch_step e (text e st.rest) (e.board.of_system h.steps.system)
    (h.steps.view e.view) 16 (by decide) h.pc (by
      change [Access.read (t.reg 10+32) .double] = _
      rw [h.input]; rfl) (by
      intro acc ha
      change acc ∈ [Access.read (s.reg 10 + 32) .double] at ha
      obtain rfl := List.mem_singleton.mp ha
      exact inputRead e st 32 (by decide) (by decide))
  have val : t.mem.read64 (s.reg 10+32) = item s 7 :=
    st.value e.valid.drbg e.valid.stackDrbg 32 (by change 32+8 ≤ 40; decide)
  have eff : retire d 16 t = (t.advance 4).put 5 (t.mem.read64 (t.reg 10+32)) := rfl
  refine ⟨_,a,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_⟩
  · have pc : t.pc = b + word 44 := h.pc
    change (retire d 16 t).pc = b + word 48
    simp only [eff,pc_put,pc_write,pc_advance,pc,BitVec.add_assoc]
    rfl
  · rw [eff]; apply preservePut _ _ _ _ _ (by decide) h.kept
  · simpa [eff] using h.stack
  · simpa [eff] using h.dst
  · simpa [eff] using h.input
  · simpa [eff] using ((congrArg (fun p => t.mem.read64 (p+32)) h.input).trans val)
  · rw [eff,memory_put,memory_advance]; exact h.mem

theorem pack17 (e : Entry b d s m) (h : Progress b d s m t n 17 7 (s.reg 10) (item s 7)) :
    ∃ u a, Progress b d s m u a 18 8 (s.reg 10) (item s 7) := by
  have st := h.stable e (by decide)
  obtain ⟨a,f⟩ := fetch_step e (text e st.rest) (e.board.of_system h.steps.system)
    (h.steps.view e.view) 17 (by decide) h.pc (by
      change [Access.write (t.reg 2+56) .double] = _
      rw [h.stack]; rfl) (by
      intro acc ha
      change acc ∈ [Access.write ((buffers b d s).pack + 56) .double] at ha
      obtain rfl := List.mem_singleton.mp ha
      exact localWrite e st 56 (by decide) (by decide))
  have eff : retire d 17 t = (t.advance 2).write (t.mem.write64 (t.reg 2+56) (t.reg 5)) := rfl
  refine ⟨_,a,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_⟩
  · have pc : t.pc = b + word 48 := h.pc
    change (retire d 17 t).pc = b + word 50
    simp only [eff,pc_put,pc_write,pc_advance,pc,BitVec.add_assoc]
    rfl
  · rw [eff]; exact h.kept
  · simpa [eff] using h.stack
  · simpa [eff] using h.dst
  · simpa [eff] using h.input
  · simpa [eff] using h.tmpVal
  · rw [eff,memory_write,h.mem,h.stack,h.tmpVal]; rfl


end Libp2p.RandomBlock.RISCV64
