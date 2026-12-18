import Proofs.PeerIdProtoRISCV64Save

noncomputable section
namespace Libp2p.PeerIdProto.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open LeanRV64D LeanRV64D.Functions
open VarintLength.RISCV64 (Encoding Site)
open MplexHeader.RISCV64 (jumpOffset jumpWord)

variable {b : Addr} {d : Relocation} {s t : CPU} {m n : Machine}
set_option maxRecDepth 16000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

structure Long (b : Addr) (d : Relocation) (s : CPU) (m : Machine)
    (t : CPU) (n : Machine) (i count : Nat) (src tmp : Addr) : Prop where
  steps : ∃ u p, Segment b d (buffers b d s) 0 s m 5 u p ∧ Segment b d (buffers b d s) 21 u p i t n
  pc : t.pc = b + word (site d i).offset
  kept : preserved s t
  stack : t.reg 2 = (buffers b d s).pack
  key : t.reg 11 = if i = 27 then s.reg 11 + 8 else s.reg 11
  input : t.reg 10 = src
  tmpVal : t.reg 5 = tmp
  mem : t.mem = fill (fun _ => tag) (buffers b d s).dst (spill s (buffers b d s).pack) count

theorem Long.stable {i k x v} (h : Long b d s m t n i k x v)
    (e : Entry b d s m) (ok : k ≤ 7) : Stable (buffers b d s) s.mem t.mem := by
  rw [h.mem]
  have sp : Stable (buffers b d s) s.mem (spill s (buffers b d s).pack) :=
    (Stable.refl _ _).localStore e.valid _ 8 (by change 8+8 ≤ 16; decide)
  exact sp.fillStable e.valid _ k ok

def count (s : CPU) := s.mem.read64 (s.reg 10 + 16)

theorem pack2 (e : Entry b d s m) (h : Progress b d s m t n 2 0 (s.reg 10) (s.reg 5)) :
    ∃ u a, Progress b d s m u a 3 0 (s.reg 10) (count s) := by
  have st := h.stable e (by decide)
  obtain ⟨a,f⟩ := fetch_step e (text e st) (e.board.of_system h.steps.system)
    (h.steps.view e.view) 2 (by decide) h.pc (by
      change [Access.read (t.reg 10+16) .double] = _
      rw [h.input]; rfl) (by
      intro acc ha
      change acc ∈ [Access.read (s.reg 10 + 16) .double] at ha
      obtain rfl := List.mem_singleton.mp ha
      exact inputRead e st 16 (by decide) (by decide))
  have val : t.mem.read64 (s.reg 10+16) = count s :=
    st.value e.valid 16 (by decide)
  have eff : retire d 2 t = (t.advance 4).put 5 (t.mem.read64 (t.reg 10+16)) := rfl
  refine ⟨_,a,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_⟩
  · have pc : t.pc = b + word 4 := h.pc
    change (retire d 2 t).pc = b + word 8
    simp only [eff,pc_put,pc_write,pc_advance,pc,BitVec.add_assoc]
    rfl
  · rw [eff]; apply preservePut _ _ _ _ _ (by decide) h.kept
  · simpa [eff] using h.stack
  · simpa [eff] using h.key
  · simpa [eff] using h.input
  · simpa [eff] using ((congrArg (fun p => t.mem.read64 (p+16)) h.input).trans val)
  · rw [eff,memory_put,memory_advance]; exact h.mem

theorem pack3 (e : Entry b d s m) (h : Progress b d s m t n 3 0 (s.reg 10) (count s)) :
    ∃ u a, Progress b d s m u a 4 0 (s.reg 10) (count s) ∧ u.reg 6 = 42 := by
  have st := h.stable e (by decide)
  obtain ⟨a,f⟩ := fetch_step e (text e st) (e.board.of_system h.steps.system)
    (h.steps.view e.view) 3 (by decide) h.pc rfl (by intro _ h; cases h)
  have eff : retire d 3 t = (t.advance 4).put 6 (t.reg 0+42) := rfl
  refine ⟨_,a,⟨.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · have pc : t.pc = b + word 8 := h.pc
    change (retire d 3 t).pc = b + word 12
    simp only [eff,pc_put,pc_write,pc_advance,pc,BitVec.add_assoc]
    rfl
  · rw [eff]; apply preservePut _ _ _ _ _ (by decide) h.kept
  · simpa [eff] using h.stack
  · simpa [eff] using h.key
  · simpa [eff] using h.input
  · simpa [eff] using h.tmpVal
  · rw [eff,memory_put,memory_advance]; exact h.mem
  · simp [eff]; rfl

theorem pack4 (e : Entry b d s m) (h : Progress b d s m t n 4 0 (s.reg 10) (count s)) (bound : t.reg 6 = 42)
    (size : (count s).toNat ≤ 42) :
    ∃ u a, Progress b d s m u a 5 0 (s.reg 10) (count s) := by
  have st := h.stable e (by decide)
  obtain ⟨a,f⟩ := fetch_step e (text e st) (e.board.of_system h.steps.system)
    (h.steps.view e.view) 4 (by decide) h.pc rfl (by intro _ h; cases h)
  have branch : (Branch.ltu.taken (t.reg 6) (t.reg 5)) = false := by
    rw [bound,h.tmpVal]
    change decide (42 < (count s).toNat) = _
    simp [size,show ¬42 < (count s).toNat by omega]
  have eff : retire d 4 t = (t.advance 4) := by
    change (if Branch.ltu.taken (t.reg 6) (t.reg 5) then { t with pc := t.pc + 68 } else t.advance 4) = _
    rw [branch]; rfl
  refine ⟨_,a,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_⟩
  · have pc : t.pc = b + word 12 := h.pc
    change (retire d 4 t).pc = b + word 16
    simp only [eff,pc_put,pc_write,pc_advance,pc,BitVec.add_assoc]
    rfl
  · rw [eff]; exact h.kept
  · simpa [eff] using h.stack
  · simpa [eff] using h.key
  · simpa [eff] using h.input
  · simpa [eff] using h.tmpVal
  · rw [eff]; exact h.mem

theorem pack5 (e : Entry b d s m) (h : Progress b d s m t n 5 0 (s.reg 10) (count s)) :
    ∃ u a, Progress b d s m u a 6 0 (s.reg 10) (item s 0) := by
  have st := h.stable e (by decide)
  obtain ⟨a,f⟩ := fetch_step e (text e st) (e.board.of_system h.steps.system)
    (h.steps.view e.view) 5 (by decide) h.pc rfl (by intro _ h; cases h)
  have eff : retire d 5 t = (t.advance 4).put 5 (t.reg 5 <<< 56) := rfl
  refine ⟨_,a,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_⟩
  · have pc : t.pc = b + word 16 := h.pc
    change (retire d 5 t).pc = b + word 20
    simp only [eff,pc_put,pc_write,pc_advance,pc,BitVec.add_assoc]
    rfl
  · rw [eff]; apply preservePut _ _ _ _ _ (by decide) h.kept
  · simpa [eff] using h.stack
  · simpa [eff] using h.key
  · simpa [eff] using h.input
  · simp only [eff,reg_put,reg_advance,h.tmpVal]; rfl
  · rw [eff,memory_put,memory_advance]; exact h.mem

theorem pack6 (e : Entry b d s m) (h : Progress b d s m t n 6 0 (s.reg 10) (item s 0)) :
    ∃ u a, Progress b d s m u a 7 1 (s.reg 10) (item s 0) := by
  have st := h.stable e (by decide)
  obtain ⟨a,f⟩ := fetch_step e (text e st) (e.board.of_system h.steps.system)
    (h.steps.view e.view) 6 (by decide) h.pc (by
      change [Access.write (t.reg 11+0) .double] = _
      rw [h.key]; simp [touches,buffers]) (by
      intro acc ha
      change acc ∈ [Access.write (s.reg 11) .double] at ha
      obtain rfl := List.mem_singleton.mp ha
      simpa [word] using (prefixWrite e st 0 (by decide) (by decide)))
  have eff : retire d 6 t = (t.advance 4).write (t.mem.write64 (t.reg 11+0) (t.reg 5)) := rfl
  refine ⟨_,a,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_⟩
  · have pc : t.pc = b + word 20 := h.pc
    change (retire d 6 t).pc = b + word 24
    simp only [eff,pc_put,pc_write,pc_advance,pc,BitVec.add_assoc]
    rfl
  · rw [eff]; exact h.kept
  · simpa [eff] using h.stack
  · simpa [eff] using h.key
  · simpa [eff] using h.input
  · simpa [eff] using h.tmpVal
  · rw [eff,memory_write,h.mem,h.key,h.tmpVal]; rfl

theorem pack7 (e : Entry b d s m) (h : Progress b d s m t n 7 1 (s.reg 10) (item s 0)) :
    ∃ u a, Progress b d s m u a 8 1 (s.reg 10) (item s 1) := by
  have st := h.stable e (by decide)
  obtain ⟨a,f⟩ := fetch_step e (text e st) (e.board.of_system h.steps.system)
    (h.steps.view e.view) 7 (by decide) h.pc (by
      change [Access.read (t.reg 10+24) .double] = _
      rw [h.input]; rfl) (by
      intro acc ha
      change acc ∈ [Access.read (s.reg 10 + 24) .double] at ha
      obtain rfl := List.mem_singleton.mp ha
      exact inputRead e st 24 (by decide) (by decide))
  have val : t.mem.read64 (s.reg 10+24) = item s 1 :=
    st.value e.valid 24 (by decide)
  have eff : retire d 7 t = (t.advance 4).put 5 (t.mem.read64 (t.reg 10+24)) := rfl
  refine ⟨_,a,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_⟩
  · have pc : t.pc = b + word 24 := h.pc
    change (retire d 7 t).pc = b + word 28
    simp only [eff,pc_put,pc_write,pc_advance,pc,BitVec.add_assoc]
    rfl
  · rw [eff]; apply preservePut _ _ _ _ _ (by decide) h.kept
  · simpa [eff] using h.stack
  · simpa [eff] using h.key
  · simpa [eff] using h.input
  · simpa [eff] using ((congrArg (fun p => t.mem.read64 (p+24)) h.input).trans val)
  · rw [eff,memory_put,memory_advance]; exact h.mem

theorem pack8 (e : Entry b d s m) (h : Progress b d s m t n 8 1 (s.reg 10) (item s 1)) :
    ∃ u a, Progress b d s m u a 9 2 (s.reg 10) (item s 1) := by
  have st := h.stable e (by decide)
  obtain ⟨a,f⟩ := fetch_step e (text e st) (e.board.of_system h.steps.system)
    (h.steps.view e.view) 8 (by decide) h.pc (by
      change [Access.write (t.reg 11+8) .double] = _
      rw [h.key]; rfl) (by
      intro acc ha
      change acc ∈ [Access.write (s.reg 11 + 8) .double] at ha
      obtain rfl := List.mem_singleton.mp ha
      exact prefixWrite e st 8 (by decide) (by decide))
  have eff : retire d 8 t = (t.advance 4).write (t.mem.write64 (t.reg 11+8) (t.reg 5)) := rfl
  refine ⟨_,a,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_⟩
  · have pc : t.pc = b + word 28 := h.pc
    change (retire d 8 t).pc = b + word 32
    simp only [eff,pc_put,pc_write,pc_advance,pc,BitVec.add_assoc]
    rfl
  · rw [eff]; exact h.kept
  · simpa [eff] using h.stack
  · simpa [eff] using h.key
  · simpa [eff] using h.input
  · simpa [eff] using h.tmpVal
  · rw [eff,memory_write,h.mem,h.key,h.tmpVal]; rfl

theorem pack9 (e : Entry b d s m) (h : Progress b d s m t n 9 2 (s.reg 10) (item s 1)) :
    ∃ u a, Progress b d s m u a 10 2 (s.reg 10) (item s 2) := by
  have st := h.stable e (by decide)
  obtain ⟨a,f⟩ := fetch_step e (text e st) (e.board.of_system h.steps.system)
    (h.steps.view e.view) 9 (by decide) h.pc (by
      change [Access.read (t.reg 10+32) .double] = _
      rw [h.input]; rfl) (by
      intro acc ha
      change acc ∈ [Access.read (s.reg 10 + 32) .double] at ha
      obtain rfl := List.mem_singleton.mp ha
      exact inputRead e st 32 (by decide) (by decide))
  have val : t.mem.read64 (s.reg 10+32) = item s 2 :=
    st.value e.valid 32 (by decide)
  have eff : retire d 9 t = (t.advance 4).put 5 (t.mem.read64 (t.reg 10+32)) := rfl
  refine ⟨_,a,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_⟩
  · have pc : t.pc = b + word 32 := h.pc
    change (retire d 9 t).pc = b + word 36
    simp only [eff,pc_put,pc_write,pc_advance,pc,BitVec.add_assoc]
    rfl
  · rw [eff]; apply preservePut _ _ _ _ _ (by decide) h.kept
  · simpa [eff] using h.stack
  · simpa [eff] using h.key
  · simpa [eff] using h.input
  · simpa [eff] using ((congrArg (fun p => t.mem.read64 (p+32)) h.input).trans val)
  · rw [eff,memory_put,memory_advance]; exact h.mem

theorem pack10 (e : Entry b d s m) (h : Progress b d s m t n 10 2 (s.reg 10) (item s 2)) :
    ∃ u a, Progress b d s m u a 11 3 (s.reg 10) (item s 2) := by
  have st := h.stable e (by decide)
  obtain ⟨a,f⟩ := fetch_step e (text e st) (e.board.of_system h.steps.system)
    (h.steps.view e.view) 10 (by decide) h.pc (by
      change [Access.write (t.reg 11+16) .double] = _
      rw [h.key]; rfl) (by
      intro acc ha
      change acc ∈ [Access.write (s.reg 11 + 16) .double] at ha
      obtain rfl := List.mem_singleton.mp ha
      exact prefixWrite e st 16 (by decide) (by decide))
  have eff : retire d 10 t = (t.advance 4).write (t.mem.write64 (t.reg 11+16) (t.reg 5)) := rfl
  refine ⟨_,a,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_⟩
  · have pc : t.pc = b + word 36 := h.pc
    change (retire d 10 t).pc = b + word 40
    simp only [eff,pc_put,pc_write,pc_advance,pc,BitVec.add_assoc]
    rfl
  · rw [eff]; exact h.kept
  · simpa [eff] using h.stack
  · simpa [eff] using h.key
  · simpa [eff] using h.input
  · simpa [eff] using h.tmpVal
  · rw [eff,memory_write,h.mem,h.key,h.tmpVal]; rfl

theorem pack11 (e : Entry b d s m) (h : Progress b d s m t n 11 3 (s.reg 10) (item s 2)) :
    ∃ u a, Progress b d s m u a 12 3 (s.reg 10) (item s 3) := by
  have st := h.stable e (by decide)
  obtain ⟨a,f⟩ := fetch_step e (text e st) (e.board.of_system h.steps.system)
    (h.steps.view e.view) 11 (by decide) h.pc (by
      change [Access.read (t.reg 10+40) .double] = _
      rw [h.input]; rfl) (by
      intro acc ha
      change acc ∈ [Access.read (s.reg 10 + 40) .double] at ha
      obtain rfl := List.mem_singleton.mp ha
      exact inputRead e st 40 (by decide) (by decide))
  have val : t.mem.read64 (s.reg 10+40) = item s 3 :=
    st.value e.valid 40 (by decide)
  have eff : retire d 11 t = (t.advance 4).put 5 (t.mem.read64 (t.reg 10+40)) := rfl
  refine ⟨_,a,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_⟩
  · have pc : t.pc = b + word 40 := h.pc
    change (retire d 11 t).pc = b + word 44
    simp only [eff,pc_put,pc_write,pc_advance,pc,BitVec.add_assoc]
    rfl
  · rw [eff]; apply preservePut _ _ _ _ _ (by decide) h.kept
  · simpa [eff] using h.stack
  · simpa [eff] using h.key
  · simpa [eff] using h.input
  · simpa [eff] using ((congrArg (fun p => t.mem.read64 (p+40)) h.input).trans val)
  · rw [eff,memory_put,memory_advance]; exact h.mem

theorem pack12 (e : Entry b d s m) (h : Progress b d s m t n 12 3 (s.reg 10) (item s 3)) :
    ∃ u a, Progress b d s m u a 13 4 (s.reg 10) (item s 3) := by
  have st := h.stable e (by decide)
  obtain ⟨a,f⟩ := fetch_step e (text e st) (e.board.of_system h.steps.system)
    (h.steps.view e.view) 12 (by decide) h.pc (by
      change [Access.write (t.reg 11+24) .double] = _
      rw [h.key]; rfl) (by
      intro acc ha
      change acc ∈ [Access.write (s.reg 11 + 24) .double] at ha
      obtain rfl := List.mem_singleton.mp ha
      exact prefixWrite e st 24 (by decide) (by decide))
  have eff : retire d 12 t = (t.advance 4).write (t.mem.write64 (t.reg 11+24) (t.reg 5)) := rfl
  refine ⟨_,a,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_⟩
  · have pc : t.pc = b + word 44 := h.pc
    change (retire d 12 t).pc = b + word 48
    simp only [eff,pc_put,pc_write,pc_advance,pc,BitVec.add_assoc]
    rfl
  · rw [eff]; exact h.kept
  · simpa [eff] using h.stack
  · simpa [eff] using h.key
  · simpa [eff] using h.input
  · simpa [eff] using h.tmpVal
  · rw [eff,memory_write,h.mem,h.key,h.tmpVal]; rfl

theorem pack13 (e : Entry b d s m) (h : Progress b d s m t n 13 4 (s.reg 10) (item s 3)) :
    ∃ u a, Progress b d s m u a 14 4 (s.reg 10) (item s 4) := by
  have st := h.stable e (by decide)
  obtain ⟨a,f⟩ := fetch_step e (text e st) (e.board.of_system h.steps.system)
    (h.steps.view e.view) 13 (by decide) h.pc (by
      change [Access.read (t.reg 10+48) .double] = _
      rw [h.input]; rfl) (by
      intro acc ha
      change acc ∈ [Access.read (s.reg 10 + 48) .double] at ha
      obtain rfl := List.mem_singleton.mp ha
      exact inputRead e st 48 (by decide) (by decide))
  have val : t.mem.read64 (s.reg 10+48) = item s 4 :=
    st.value e.valid 48 (by decide)
  have eff : retire d 13 t = (t.advance 4).put 5 (t.mem.read64 (t.reg 10+48)) := rfl
  refine ⟨_,a,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_⟩
  · have pc : t.pc = b + word 48 := h.pc
    change (retire d 13 t).pc = b + word 52
    simp only [eff,pc_put,pc_write,pc_advance,pc,BitVec.add_assoc]
    rfl
  · rw [eff]; apply preservePut _ _ _ _ _ (by decide) h.kept
  · simpa [eff] using h.stack
  · simpa [eff] using h.key
  · simpa [eff] using h.input
  · simpa [eff] using ((congrArg (fun p => t.mem.read64 (p+48)) h.input).trans val)
  · rw [eff,memory_put,memory_advance]; exact h.mem

theorem pack14 (e : Entry b d s m) (h : Progress b d s m t n 14 4 (s.reg 10) (item s 4)) :
    ∃ u a, Progress b d s m u a 15 5 (s.reg 10) (item s 4) := by
  have st := h.stable e (by decide)
  obtain ⟨a,f⟩ := fetch_step e (text e st) (e.board.of_system h.steps.system)
    (h.steps.view e.view) 14 (by decide) h.pc (by
      change [Access.write (t.reg 11+32) .double] = _
      rw [h.key]; rfl) (by
      intro acc ha
      change acc ∈ [Access.write (s.reg 11 + 32) .double] at ha
      obtain rfl := List.mem_singleton.mp ha
      exact prefixWrite e st 32 (by decide) (by decide))
  have eff : retire d 14 t = (t.advance 4).write (t.mem.write64 (t.reg 11+32) (t.reg 5)) := rfl
  refine ⟨_,a,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_⟩
  · have pc : t.pc = b + word 52 := h.pc
    change (retire d 14 t).pc = b + word 56
    simp only [eff,pc_put,pc_write,pc_advance,pc,BitVec.add_assoc]
    rfl
  · rw [eff]; exact h.kept
  · simpa [eff] using h.stack
  · simpa [eff] using h.key
  · simpa [eff] using h.input
  · simpa [eff] using h.tmpVal
  · rw [eff,memory_write,h.mem,h.key,h.tmpVal]; rfl

theorem pack15 (e : Entry b d s m) (h : Progress b d s m t n 15 5 (s.reg 10) (item s 4)) :
    ∃ u a, Progress b d s m u a 16 5 (s.reg 10) (item s 5) := by
  have st := h.stable e (by decide)
  obtain ⟨a,f⟩ := fetch_step e (text e st) (e.board.of_system h.steps.system)
    (h.steps.view e.view) 15 (by decide) h.pc (by
      change [Access.read (t.reg 10+56) .double] = _
      rw [h.input]; rfl) (by
      intro acc ha
      change acc ∈ [Access.read (s.reg 10 + 56) .double] at ha
      obtain rfl := List.mem_singleton.mp ha
      exact inputRead e st 56 (by decide) (by decide))
  have val : t.mem.read64 (s.reg 10+56) = item s 5 :=
    st.value e.valid 56 (by decide)
  have eff : retire d 15 t = (t.advance 4).put 5 (t.mem.read64 (t.reg 10+56)) := rfl
  refine ⟨_,a,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_⟩
  · have pc : t.pc = b + word 56 := h.pc
    change (retire d 15 t).pc = b + word 60
    simp only [eff,pc_put,pc_write,pc_advance,pc,BitVec.add_assoc]
    rfl
  · rw [eff]; apply preservePut _ _ _ _ _ (by decide) h.kept
  · simpa [eff] using h.stack
  · simpa [eff] using h.key
  · simpa [eff] using h.input
  · simpa [eff] using ((congrArg (fun p => t.mem.read64 (p+56)) h.input).trans val)
  · rw [eff,memory_put,memory_advance]; exact h.mem

theorem pack16 (e : Entry b d s m) (h : Progress b d s m t n 16 5 (s.reg 10) (item s 5)) :
    ∃ u a, Progress b d s m u a 17 6 (s.reg 10) (item s 5) := by
  have st := h.stable e (by decide)
  obtain ⟨a,f⟩ := fetch_step e (text e st) (e.board.of_system h.steps.system)
    (h.steps.view e.view) 16 (by decide) h.pc (by
      change [Access.write (t.reg 11+40) .double] = _
      rw [h.key]; rfl) (by
      intro acc ha
      change acc ∈ [Access.write (s.reg 11 + 40) .double] at ha
      obtain rfl := List.mem_singleton.mp ha
      exact prefixWrite e st 40 (by decide) (by decide))
  have eff : retire d 16 t = (t.advance 4).write (t.mem.write64 (t.reg 11+40) (t.reg 5)) := rfl
  refine ⟨_,a,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_⟩
  · have pc : t.pc = b + word 60 := h.pc
    change (retire d 16 t).pc = b + word 64
    simp only [eff,pc_put,pc_write,pc_advance,pc,BitVec.add_assoc]
    rfl
  · rw [eff]; exact h.kept
  · simpa [eff] using h.stack
  · simpa [eff] using h.key
  · simpa [eff] using h.input
  · simpa [eff] using h.tmpVal
  · rw [eff,memory_write,h.mem,h.key,h.tmpVal]; rfl

theorem pack17 (e : Entry b d s m) (h : Progress b d s m t n 17 6 (s.reg 10) (item s 5)) :
    ∃ u a, Progress b d s m u a 18 6 (s.reg 10) (item s 6) := by
  have st := h.stable e (by decide)
  obtain ⟨a,f⟩ := fetch_step e (text e st) (e.board.of_system h.steps.system)
    (h.steps.view e.view) 17 (by decide) h.pc (by
      change [Access.read (t.reg 10+64) .double] = _
      rw [h.input]; rfl) (by
      intro acc ha
      change acc ∈ [Access.read (s.reg 10 + 64) .double] at ha
      obtain rfl := List.mem_singleton.mp ha
      exact inputRead e st 64 (by decide) (by decide))
  have val : t.mem.read64 (s.reg 10+64) = item s 6 :=
    st.value e.valid 64 (by decide)
  have eff : retire d 17 t = (t.advance 4).put 5 (t.mem.read64 (t.reg 10+64)) := rfl
  refine ⟨_,a,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_⟩
  · have pc : t.pc = b + word 64 := h.pc
    change (retire d 17 t).pc = b + word 68
    simp only [eff,pc_put,pc_write,pc_advance,pc,BitVec.add_assoc]
    rfl
  · rw [eff]; apply preservePut _ _ _ _ _ (by decide) h.kept
  · simpa [eff] using h.stack
  · simpa [eff] using h.key
  · simpa [eff] using h.input
  · simpa [eff] using ((congrArg (fun p => t.mem.read64 (p+64)) h.input).trans val)
  · rw [eff,memory_put,memory_advance]; exact h.mem

theorem pack18 (e : Entry b d s m) (h : Progress b d s m t n 18 6 (s.reg 10) (item s 6)) :
    ∃ u a, Progress b d s m u a 19 7 (s.reg 10) (item s 6) := by
  have st := h.stable e (by decide)
  obtain ⟨a,f⟩ := fetch_step e (text e st) (e.board.of_system h.steps.system)
    (h.steps.view e.view) 18 (by decide) h.pc (by
      change [Access.write (t.reg 11+48) .double] = _
      rw [h.key]; rfl) (by
      intro acc ha
      change acc ∈ [Access.write (s.reg 11 + 48) .double] at ha
      obtain rfl := List.mem_singleton.mp ha
      exact prefixWrite e st 48 (by decide) (by decide))
  have eff : retire d 18 t = (t.advance 4).write (t.mem.write64 (t.reg 11+48) (t.reg 5)) := rfl
  refine ⟨_,a,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_⟩
  · have pc : t.pc = b + word 68 := h.pc
    change (retire d 18 t).pc = b + word 72
    simp only [eff,pc_put,pc_write,pc_advance,pc,BitVec.add_assoc]
    rfl
  · rw [eff]; exact h.kept
  · simpa [eff] using h.stack
  · simpa [eff] using h.key
  · simpa [eff] using h.input
  · simpa [eff] using h.tmpVal
  · rw [eff,memory_write,h.mem,h.key,h.tmpVal]; rfl

theorem pack19 (e : Entry b d s m) (h : Progress b d s m t n 19 7 (s.reg 10) (item s 6)) :
    ∃ u a, Progress b d s m u a 20 7 0 (item s 6) := by
  have st := h.stable e (by decide)
  obtain ⟨a,f⟩ := fetch_step e (text e st) (e.board.of_system h.steps.system)
    (h.steps.view e.view) 19 (by decide) h.pc rfl (by intro _ h; cases h)
  have eff : retire d 19 t = (t.advance 4).put 10 (t.reg 0+0) := rfl
  refine ⟨_,a,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_⟩
  · have pc : t.pc = b + word 72 := h.pc
    change (retire d 19 t).pc = b + word 76
    simp only [eff,pc_put,pc_write,pc_advance,pc,BitVec.add_assoc]
    rfl
  · rw [eff]; apply preservePut _ _ _ _ _ (by decide) h.kept
  · simpa [eff] using h.stack
  · simpa [eff] using h.key
  · simp [eff]; rfl
  · simpa [eff] using h.tmpVal
  · rw [eff,memory_put,memory_advance]; exact h.mem

theorem pack4Long (e : Entry b d s m) (h : Progress b d s m t n 4 0 (s.reg 10) (count s)) (bound : t.reg 6 = 42)
    (size : 42 < (count s).toNat) :
    ∃ u a, Long b d s m u a 21 0 (s.reg 10) (count s) := by
  have st := h.stable e (by decide)
  obtain ⟨a,f⟩ := fetch_step e (text e st) (e.board.of_system h.steps.system)
    (h.steps.view e.view) 4 (by decide) h.pc rfl (by intro _ h; cases h)
  have branch : (Branch.ltu.taken (t.reg 6) (t.reg 5)) = true := by
    rw [bound,h.tmpVal]
    change decide (42 < (count s).toNat) = _
    simp [size,show 42 < (count s).toNat by omega]
  have eff : retire d 4 t = { t with pc := t.pc + 68 } := by
    change (if Branch.ltu.taken (t.reg 6) (t.reg 5) then { t with pc := t.pc + 68 } else t.advance 4) = _
    rw [branch]; rfl
  refine ⟨_,a,⟨_,_,.snoc h.steps f,.start⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · have pc : t.pc = b + word 12 := h.pc
    change (retire d 4 t).pc = b + word 80
    simp only [eff,pc_put,pc_write,pc_advance,pc,BitVec.add_assoc]
    rfl
  · rw [eff]; exact h.kept
  · simpa [eff] using h.stack
  · simpa [eff] using h.key
  · simpa [eff] using h.input
  · simpa [eff] using h.tmpVal
  · rw [eff]; exact h.mem

theorem pack21 (e : Entry b d s m) (h : Long b d s m t n 21 0 (s.reg 10) (count s)) :
    ∃ u a, Long b d s m u a 22 0 (s.reg 10) 32 := by
  have st := h.stable e (by decide)
  obtain ⟨start,j,first,rest⟩ := h.steps
  obtain ⟨a,f⟩ := fetch_step e (text e st) (e.board.of_system (first.system.trans rest.system))
    (rest.view (first.view e.view)) 21 (by decide) h.pc rfl (by intro _ h; cases h)
  have saved : t.reg 11 = s.reg 11 := by simpa using h.key
  have eff : retire d 21 t = (t.advance 4).put 5 (t.reg 0+32) := rfl
  refine ⟨_,a,⟨start,j,first,.snoc rest f⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · have pc : t.pc = b + word 80 := h.pc
    change (retire d 21 t).pc = b + word 84
    simp only [eff,pc_put,pc_write,pc_advance,pc,BitVec.add_assoc]
    rfl
  · rw [eff]; apply preservePut _ _ _ _ _ (by decide) h.kept
  · simpa [eff] using h.stack
  · simpa [eff] using saved
  · simpa [eff] using h.input
  · simp only [eff,reg_put,reg_advance,h.tmpVal]; rfl
  · rw [eff,memory_put,memory_advance]; exact h.mem

theorem pack22 (e : Entry b d s m) (h : Long b d s m t n 22 0 (s.reg 10) 32) :
    ∃ u a, Long b d s m u a 23 0 (s.reg 10) 8192 := by
  have st := h.stable e (by decide)
  obtain ⟨start,j,first,rest⟩ := h.steps
  obtain ⟨a,f⟩ := fetch_step e (text e st) (e.board.of_system (first.system.trans rest.system))
    (rest.view (first.view e.view)) 22 (by decide) h.pc rfl (by intro _ h; cases h)
  have saved : t.reg 11 = s.reg 11 := by simpa using h.key
  have eff : retire d 22 t = (t.advance 4).put 5 (t.reg 5 <<< 8) := rfl
  refine ⟨_,a,⟨start,j,first,.snoc rest f⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · have pc : t.pc = b + word 84 := h.pc
    change (retire d 22 t).pc = b + word 88
    simp only [eff,pc_put,pc_write,pc_advance,pc,BitVec.add_assoc]
    rfl
  · rw [eff]; apply preservePut _ _ _ _ _ (by decide) h.kept
  · simpa [eff] using h.stack
  · simpa [eff] using saved
  · simpa [eff] using h.input
  · simp only [eff,reg_put,reg_advance,h.tmpVal]; rfl
  · rw [eff,memory_put,memory_advance]; exact h.mem

theorem pack23 (e : Entry b d s m) (h : Long b d s m t n 23 0 (s.reg 10) 8192) :
    ∃ u a, Long b d s m u a 24 0 (s.reg 10) 8210 := by
  have st := h.stable e (by decide)
  obtain ⟨start,j,first,rest⟩ := h.steps
  obtain ⟨a,f⟩ := fetch_step e (text e st) (e.board.of_system (first.system.trans rest.system))
    (rest.view (first.view e.view)) 23 (by decide) h.pc rfl (by intro _ h; cases h)
  have saved : t.reg 11 = s.reg 11 := by simpa using h.key
  have eff : retire d 23 t = (t.advance 4).put 5 (t.reg 5 + 18) := rfl
  refine ⟨_,a,⟨start,j,first,.snoc rest f⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · have pc : t.pc = b + word 88 := h.pc
    change (retire d 23 t).pc = b + word 92
    simp only [eff,pc_put,pc_write,pc_advance,pc,BitVec.add_assoc]
    rfl
  · rw [eff]; apply preservePut _ _ _ _ _ (by decide) h.kept
  · simpa [eff] using h.stack
  · simpa [eff] using saved
  · simpa [eff] using h.input
  · simp only [eff,reg_put,reg_advance,h.tmpVal]; rfl
  · rw [eff,memory_put,memory_advance]; exact h.mem

theorem pack24 (e : Entry b d s m) (h : Long b d s m t n 24 0 (s.reg 10) 8210) :
    ∃ u a, Long b d s m u a 25 0 (s.reg 10) tag := by
  have st := h.stable e (by decide)
  obtain ⟨start,j,first,rest⟩ := h.steps
  obtain ⟨a,f⟩ := fetch_step e (text e st) (e.board.of_system (first.system.trans rest.system))
    (rest.view (first.view e.view)) 24 (by decide) h.pc rfl (by intro _ h; cases h)
  have saved : t.reg 11 = s.reg 11 := by simpa using h.key
  have eff : retire d 24 t = (t.advance 4).put 5 (t.reg 5 <<< 48) := rfl
  refine ⟨_,a,⟨start,j,first,.snoc rest f⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · have pc : t.pc = b + word 92 := h.pc
    change (retire d 24 t).pc = b + word 96
    simp only [eff,pc_put,pc_write,pc_advance,pc,BitVec.add_assoc]
    rfl
  · rw [eff]; apply preservePut _ _ _ _ _ (by decide) h.kept
  · simpa [eff] using h.stack
  · simpa [eff] using saved
  · simpa [eff] using h.input
  · simp only [eff,reg_put,reg_advance,h.tmpVal]; rfl
  · rw [eff,memory_put,memory_advance]; exact h.mem

theorem pack25 (e : Entry b d s m) (h : Long b d s m t n 25 0 (s.reg 10) tag) :
    ∃ u a, Long b d s m u a 26 1 (s.reg 10) tag := by
  have st := h.stable e (by decide)
  obtain ⟨start,j,first,rest⟩ := h.steps
  obtain ⟨a,f⟩ := fetch_step e (text e st) (e.board.of_system (first.system.trans rest.system))
    (rest.view (first.view e.view)) 25 (by decide) h.pc (by
      change [Access.write (t.reg 11+0) .double] = _
      rw [h.key]; simp [touches,buffers]) (by
      intro acc ha
      change acc ∈ [Access.write (s.reg 11) .double] at ha
      obtain rfl := List.mem_singleton.mp ha
      simpa [word] using (prefixWrite e st 0 (by decide) (by decide)))
  have saved : t.reg 11 = s.reg 11 := by simpa using h.key
  have eff : retire d 25 t = (t.advance 4).write (t.mem.write64 (t.reg 11+0) (t.reg 5)) := rfl
  refine ⟨_,a,⟨start,j,first,.snoc rest f⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · have pc : t.pc = b + word 96 := h.pc
    change (retire d 25 t).pc = b + word 100
    simp only [eff,pc_put,pc_write,pc_advance,pc,BitVec.add_assoc]
    rfl
  · rw [eff]; exact h.kept
  · simpa [eff] using h.stack
  · simpa [eff] using saved
  · simpa [eff] using h.input
  · simpa [eff] using h.tmpVal
  · rw [eff,memory_write,h.mem,saved,h.tmpVal]; rfl

theorem pack26 (e : Entry b d s m) (h : Long b d s m t n 26 1 (s.reg 10) tag) :
    ∃ u a, Long b d s m u a 27 1 (s.reg 10) tag := by
  have st := h.stable e (by decide)
  obtain ⟨start,j,first,rest⟩ := h.steps
  obtain ⟨a,f⟩ := fetch_step e (text e st) (e.board.of_system (first.system.trans rest.system))
    (rest.view (first.view e.view)) 26 (by decide) h.pc rfl (by intro _ h; cases h)
  have saved : t.reg 11 = s.reg 11 := by simpa using h.key
  have eff : retire d 26 t = (t.advance 4).put 11 (t.reg 11 + 8) := rfl
  refine ⟨_,a,⟨start,j,first,.snoc rest f⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · have pc : t.pc = b + word 100 := h.pc
    change (retire d 26 t).pc = b + word 104
    simp only [eff,pc_put,pc_write,pc_advance,pc,BitVec.add_assoc]
    rfl
  · rw [eff]; apply preservePut _ _ _ _ _ (by decide) h.kept
  · simpa [eff] using h.stack
  · simp only [eff,reg_put,reg_advance,saved]; rfl
  · simpa [eff] using h.input
  · simpa [eff] using h.tmpVal
  · rw [eff,memory_put,memory_advance]; exact h.mem


end Libp2p.PeerIdProto.RISCV64
