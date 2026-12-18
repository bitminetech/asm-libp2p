import Proofs.NsMixHashRISCV64Save

noncomputable section
namespace Libp2p.NsMixHash.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open LeanRV64D LeanRV64D.Functions
open VarintLength.RISCV64 (Encoding Site)
open MplexHeader.RISCV64 (jumpOffset jumpWord)

variable {b : Addr} {d : Relocation} {s t : CPU} {m n : Machine}
set_option maxRecDepth 16000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

theorem pack2 (e : Entry b d s m) (h : Progress b d s m t n 2 0 (s.reg 10) (s.reg 5)) :
    ∃ u a, Progress b d s m u a 3 0 (s.reg 10) (item s 0) := by
  have st := h.stable e (by decide)
  obtain ⟨a,f⟩ := fetch_step e (text e st) (e.board.of_system h.steps.system)
    (h.steps.view e.view) 2 (by decide) h.pc (by
      change [Access.read (t.reg 11+0) .double] = _
      rw [h.key]; rfl) (by
      intro acc ha
      change acc ∈ [Access.read (s.reg 11 + 0) .double] at ha
      obtain rfl := List.mem_singleton.mp ha
      exact keyRead e st 0 (by decide) (by decide))
  have val : t.mem.read64 (s.reg 11+0) = item s 0 :=
    st.value e.valid 0 (by change 0+8 ≤ 32; decide)
  have eff : retire d 2 t = (t.advance 4).put 5 (t.mem.read64 (t.reg 11+0)) := rfl
  refine ⟨_,a,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_⟩
  · have pc : t.pc = b + word 4 := h.pc
    change (retire d 2 t).pc = b + word 8
    simp only [eff,pc_put,pc_write,pc_advance,pc,BitVec.add_assoc]
    rfl
  · rw [eff]; apply preservePut _ _ _ _ _ (by decide) h.kept
  · simpa [eff] using h.stack
  · simpa [eff] using h.key
  · simpa [eff] using h.input
  · simpa [eff] using ((congrArg (fun p => t.mem.read64 (p+0)) h.key).trans val)
  · rw [eff,memory_put,memory_advance]; exact h.mem

theorem pack3 (e : Entry b d s m) (h : Progress b d s m t n 3 0 (s.reg 10) (item s 0)) :
    ∃ u a, Progress b d s m u a 4 1 (s.reg 10) (item s 0) := by
  have st := h.stable e (by decide)
  obtain ⟨a,f⟩ := fetch_step e (text e st) (e.board.of_system h.steps.system)
    (h.steps.view e.view) 3 (by decide) h.pc (by
      change [Access.write (t.reg 10+24) .double] = _
      rw [h.input]; rfl) (by
      intro acc ha
      change acc ∈ [Access.write (s.reg 10 + 24) .double] at ha
      obtain rfl := List.mem_singleton.mp ha
      exact prefixWrite e st 24 (by decide) (by decide))
  have eff : retire d 3 t = (t.advance 4).write (t.mem.write64 (t.reg 10+24) (t.reg 5)) := rfl
  refine ⟨_,a,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_⟩
  · have pc : t.pc = b + word 8 := h.pc
    change (retire d 3 t).pc = b + word 12
    simp only [eff,pc_put,pc_write,pc_advance,pc,BitVec.add_assoc]
    rfl
  · rw [eff]; exact h.kept
  · simpa [eff] using h.stack
  · simpa [eff] using h.key
  · simpa [eff] using h.input
  · simpa [eff] using h.tmpVal
  · rw [eff,memory_write,h.mem,h.input,h.tmpVal]; conv => rhs; rw [fill]
    simp only [BitVec.add_assoc]; rfl

theorem pack4 (e : Entry b d s m) (h : Progress b d s m t n 4 1 (s.reg 10) (item s 0)) :
    ∃ u a, Progress b d s m u a 5 1 (s.reg 10) (item s 1) := by
  have st := h.stable e (by decide)
  obtain ⟨a,f⟩ := fetch_step e (text e st) (e.board.of_system h.steps.system)
    (h.steps.view e.view) 4 (by decide) h.pc (by
      change [Access.read (t.reg 11+8) .double] = _
      rw [h.key]; rfl) (by
      intro acc ha
      change acc ∈ [Access.read (s.reg 11 + 8) .double] at ha
      obtain rfl := List.mem_singleton.mp ha
      exact keyRead e st 8 (by decide) (by decide))
  have val : t.mem.read64 (s.reg 11+8) = item s 1 :=
    st.value e.valid 8 (by change 8+8 ≤ 32; decide)
  have eff : retire d 4 t = (t.advance 4).put 5 (t.mem.read64 (t.reg 11+8)) := rfl
  refine ⟨_,a,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_⟩
  · have pc : t.pc = b + word 12 := h.pc
    change (retire d 4 t).pc = b + word 16
    simp only [eff,pc_put,pc_write,pc_advance,pc,BitVec.add_assoc]
    rfl
  · rw [eff]; apply preservePut _ _ _ _ _ (by decide) h.kept
  · simpa [eff] using h.stack
  · simpa [eff] using h.key
  · simpa [eff] using h.input
  · simpa [eff] using ((congrArg (fun p => t.mem.read64 (p+8)) h.key).trans val)
  · rw [eff,memory_put,memory_advance]; exact h.mem

theorem pack5 (e : Entry b d s m) (h : Progress b d s m t n 5 1 (s.reg 10) (item s 1)) :
    ∃ u a, Progress b d s m u a 6 2 (s.reg 10) (item s 1) := by
  have st := h.stable e (by decide)
  obtain ⟨a,f⟩ := fetch_step e (text e st) (e.board.of_system h.steps.system)
    (h.steps.view e.view) 5 (by decide) h.pc (by
      change [Access.write (t.reg 10+32) .double] = _
      rw [h.input]; rfl) (by
      intro acc ha
      change acc ∈ [Access.write (s.reg 10 + 32) .double] at ha
      obtain rfl := List.mem_singleton.mp ha
      exact prefixWrite e st 32 (by decide) (by decide))
  have eff : retire d 5 t = (t.advance 4).write (t.mem.write64 (t.reg 10+32) (t.reg 5)) := rfl
  refine ⟨_,a,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_⟩
  · have pc : t.pc = b + word 16 := h.pc
    change (retire d 5 t).pc = b + word 20
    simp only [eff,pc_put,pc_write,pc_advance,pc,BitVec.add_assoc]
    rfl
  · rw [eff]; exact h.kept
  · simpa [eff] using h.stack
  · simpa [eff] using h.key
  · simpa [eff] using h.input
  · simpa [eff] using h.tmpVal
  · rw [eff,memory_write,h.mem,h.input,h.tmpVal]; conv => rhs; rw [fill]
    simp only [BitVec.add_assoc]; rfl

theorem pack6 (e : Entry b d s m) (h : Progress b d s m t n 6 2 (s.reg 10) (item s 1)) :
    ∃ u a, Progress b d s m u a 7 2 (s.reg 10) (item s 2) := by
  have st := h.stable e (by decide)
  obtain ⟨a,f⟩ := fetch_step e (text e st) (e.board.of_system h.steps.system)
    (h.steps.view e.view) 6 (by decide) h.pc (by
      change [Access.read (t.reg 11+16) .double] = _
      rw [h.key]; rfl) (by
      intro acc ha
      change acc ∈ [Access.read (s.reg 11 + 16) .double] at ha
      obtain rfl := List.mem_singleton.mp ha
      exact keyRead e st 16 (by decide) (by decide))
  have val : t.mem.read64 (s.reg 11+16) = item s 2 :=
    st.value e.valid 16 (by change 16+8 ≤ 32; decide)
  have eff : retire d 6 t = (t.advance 4).put 5 (t.mem.read64 (t.reg 11+16)) := rfl
  refine ⟨_,a,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_⟩
  · have pc : t.pc = b + word 20 := h.pc
    change (retire d 6 t).pc = b + word 24
    simp only [eff,pc_put,pc_write,pc_advance,pc,BitVec.add_assoc]
    rfl
  · rw [eff]; apply preservePut _ _ _ _ _ (by decide) h.kept
  · simpa [eff] using h.stack
  · simpa [eff] using h.key
  · simpa [eff] using h.input
  · simpa [eff] using ((congrArg (fun p => t.mem.read64 (p+16)) h.key).trans val)
  · rw [eff,memory_put,memory_advance]; exact h.mem

theorem pack7 (e : Entry b d s m) (h : Progress b d s m t n 7 2 (s.reg 10) (item s 2)) :
    ∃ u a, Progress b d s m u a 8 3 (s.reg 10) (item s 2) := by
  have st := h.stable e (by decide)
  obtain ⟨a,f⟩ := fetch_step e (text e st) (e.board.of_system h.steps.system)
    (h.steps.view e.view) 7 (by decide) h.pc (by
      change [Access.write (t.reg 10+40) .double] = _
      rw [h.input]; rfl) (by
      intro acc ha
      change acc ∈ [Access.write (s.reg 10 + 40) .double] at ha
      obtain rfl := List.mem_singleton.mp ha
      exact prefixWrite e st 40 (by decide) (by decide))
  have eff : retire d 7 t = (t.advance 4).write (t.mem.write64 (t.reg 10+40) (t.reg 5)) := rfl
  refine ⟨_,a,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_⟩
  · have pc : t.pc = b + word 24 := h.pc
    change (retire d 7 t).pc = b + word 28
    simp only [eff,pc_put,pc_write,pc_advance,pc,BitVec.add_assoc]
    rfl
  · rw [eff]; exact h.kept
  · simpa [eff] using h.stack
  · simpa [eff] using h.key
  · simpa [eff] using h.input
  · simpa [eff] using h.tmpVal
  · rw [eff,memory_write,h.mem,h.input,h.tmpVal]; conv => rhs; rw [fill]
    simp only [BitVec.add_assoc]; rfl

theorem pack8 (e : Entry b d s m) (h : Progress b d s m t n 8 3 (s.reg 10) (item s 2)) :
    ∃ u a, Progress b d s m u a 9 3 (s.reg 10) (item s 3) := by
  have st := h.stable e (by decide)
  obtain ⟨a,f⟩ := fetch_step e (text e st) (e.board.of_system h.steps.system)
    (h.steps.view e.view) 8 (by decide) h.pc (by
      change [Access.read (t.reg 11+24) .double] = _
      rw [h.key]; rfl) (by
      intro acc ha
      change acc ∈ [Access.read (s.reg 11 + 24) .double] at ha
      obtain rfl := List.mem_singleton.mp ha
      exact keyRead e st 24 (by decide) (by decide))
  have val : t.mem.read64 (s.reg 11+24) = item s 3 :=
    st.value e.valid 24 (by change 24+8 ≤ 32; decide)
  have eff : retire d 8 t = (t.advance 4).put 5 (t.mem.read64 (t.reg 11+24)) := rfl
  refine ⟨_,a,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_⟩
  · have pc : t.pc = b + word 28 := h.pc
    change (retire d 8 t).pc = b + word 32
    simp only [eff,pc_put,pc_write,pc_advance,pc,BitVec.add_assoc]
    rfl
  · rw [eff]; apply preservePut _ _ _ _ _ (by decide) h.kept
  · simpa [eff] using h.stack
  · simpa [eff] using h.key
  · simpa [eff] using h.input
  · simpa [eff] using ((congrArg (fun p => t.mem.read64 (p+24)) h.key).trans val)
  · rw [eff,memory_put,memory_advance]; exact h.mem

theorem pack9 (e : Entry b d s m) (h : Progress b d s m t n 9 3 (s.reg 10) (item s 3)) :
    ∃ u a, Progress b d s m u a 10 4 (s.reg 10) (item s 3) := by
  have st := h.stable e (by decide)
  obtain ⟨a,f⟩ := fetch_step e (text e st) (e.board.of_system h.steps.system)
    (h.steps.view e.view) 9 (by decide) h.pc (by
      change [Access.write (t.reg 10+48) .double] = _
      rw [h.input]; rfl) (by
      intro acc ha
      change acc ∈ [Access.write (s.reg 10 + 48) .double] at ha
      obtain rfl := List.mem_singleton.mp ha
      exact prefixWrite e st 48 (by decide) (by decide))
  have eff : retire d 9 t = (t.advance 4).write (t.mem.write64 (t.reg 10+48) (t.reg 5)) := rfl
  refine ⟨_,a,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_⟩
  · have pc : t.pc = b + word 32 := h.pc
    change (retire d 9 t).pc = b + word 36
    simp only [eff,pc_put,pc_write,pc_advance,pc,BitVec.add_assoc]
    rfl
  · rw [eff]; exact h.kept
  · simpa [eff] using h.stack
  · simpa [eff] using h.key
  · simpa [eff] using h.input
  · simpa [eff] using h.tmpVal
  · rw [eff,memory_write,h.mem,h.input,h.tmpVal]; conv => rhs; rw [fill]
    simp only [BitVec.add_assoc]; rfl


end Libp2p.NsMixHash.RISCV64
