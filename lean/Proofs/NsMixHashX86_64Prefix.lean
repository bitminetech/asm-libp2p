import Proofs.NsMixHashX86_64Steps

namespace Libp2p.NsMixHash.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64 byteView_write64 platformState savedReg)
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

variable {b : Val} {d : Relocation} {s t : Cpu}

def item (s : Cpu) := lane (byteView s.mem) s.regs.rsi

structure Progress (b : Val) (d : Relocation) (s t : Cpu) (i offset n : Nat) (a p : Val) : Prop where
  steps : Segment b d (buffers b d s) 0 s i t
  pc : t.rip = b + word offset
  live : t.ms = none
  platform : platformState t = platformState s
  regs : t.regs = {s.regs with rsp := (buffers b d s).pack, rax := a, rdi := p}
  mem : byteView t.mem = fill (item s) ((buffers b d s).transcript + 24) (byteView s.mem) n

theorem Progress.stable {i o n : Nat} {a p : Val} (h : Progress b d s t i o n a p)
    (e : Entry b d s) (ok : n ≤ 4) :
    Stable (buffers b d s) (byteView s.mem) (byteView t.mem) := by
  rw [h.mem]
  exact (Stable.refl _ _).fillStable e.valid _ _ ok

theorem beginPack (e : Entry b d s) :
    ∃ t, Progress b d s t 1 4 0 s.regs.rax s.regs.rdi := by
  have f := fetch_step e 0 (by decide) (by simpa [show offsets[0]! = 0 by rfl, word] using e.pc)
    e.live (Stable.refl _ _) (by rfl)
  obtain ⟨regs,mem,pc,live,platform⟩ := reserve s e.live
  refine ⟨_, .snoc .start f, ?_, live, platform, regs, ?_⟩
  · exact pc.trans (congrArg (· + 4) e.pc)
  · exact congrArg byteView mem

theorem pack1 (e : Entry b d s) (h : Progress b d s t 1 4 0 s.regs.rax s.regs.rdi) :
    ∃ u, Progress b d s u 2 7 0 (item s 0) s.regs.rdi := by
  have st := h.stable e (by decide)
  have f := fetch_step e 1 (by decide) h.pc h.live st (by
    change operands (⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 0}), 3⟩) t = _
    simp only [operands,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
      Ea.addr,Ea.offset,h.regs,Regs.get]
    change _ = some [Crypto.ARM64.Imported.DataAccess.mk false (s.regs.rsi + 0) 8]
    simp only [show ∀ x : Val, x + 0 = x by intro x; exact BitVec.add_zero x]
    rfl)
  obtain ⟨regs,mem,pc,live,platform⟩ := loadWord t h.live .rsi 0 3
  refine ⟨_, .snoc h.steps f, ?_, live, platform.trans h.platform, ?_, ?_⟩
  · refine pc.trans ?_
    rw [h.pc,BitVec.add_assoc]; rfl
  · refine regs.trans ?_
    rw [h.regs]
    have eq : (byteView t.mem).read64 (s.regs.rsi + 0) = item s 0 :=
      st.value e.valid 0 (by decide : 0+8 ≤ 32)
    rw [byteView_read64]
    change ({s.regs with rsp := (buffers b d s).pack, rax := (byteView t.mem).read64 (s.regs.rsi + 0)} : Regs) = _
    rw [eq]
  · exact (congrArg byteView mem).trans h.mem

theorem pack2 (e : Entry b d s) (h : Progress b d s t 2 7 0 (item s 0) s.regs.rdi) :
    ∃ u, Progress b d s u 3 11 1 (item s 0) s.regs.rdi := by
  have st := h.stable e (by decide)
  have f := fetch_step e 2 (by decide) h.pc h.live st (by
    change operands (⟨.mov .q (.mem {base := some .rdi, disp := 24}) (.reg .rax), 4⟩) t = _
    simp only [operands,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
      Ea.addr,Ea.offset,h.regs,Regs.get]
    simp only [show ∀ x : Val, x + 0 = x by intro x; exact BitVec.add_zero x]
    rfl)
  obtain ⟨regs,mem,pc,live,platform⟩ := putWord t h.live 24
  refine ⟨_, .snoc h.steps f, ?_, live, platform.trans h.platform, ?_, ?_⟩
  · refine pc.trans ?_
    rw [h.pc,BitVec.add_assoc]; rfl
  · refine regs.trans ?_
    rw [h.regs]
  · refine (congrArg byteView mem).trans ?_
    rw [byteView_write64,h.mem,h.regs]; conv => rhs; rw [fill]
    simp only [BitVec.add_assoc]; rfl

theorem pack3 (e : Entry b d s) (h : Progress b d s t 3 11 1 (item s 0) s.regs.rdi) :
    ∃ u, Progress b d s u 4 15 1 (item s 1) s.regs.rdi := by
  have st := h.stable e (by decide)
  have f := fetch_step e 3 (by decide) h.pc h.live st (by
    change operands (⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 8}), 4⟩) t = _
    simp only [operands,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
      Ea.addr,Ea.offset,h.regs,Regs.get]
    simp only [show ∀ x : Val, x + 0 = x by intro x; exact BitVec.add_zero x]
    rfl)
  obtain ⟨regs,mem,pc,live,platform⟩ := loadWord t h.live .rsi 8 4
  refine ⟨_, .snoc h.steps f, ?_, live, platform.trans h.platform, ?_, ?_⟩
  · refine pc.trans ?_
    rw [h.pc,BitVec.add_assoc]; rfl
  · refine regs.trans ?_
    rw [h.regs]
    have eq : (byteView t.mem).read64 (s.regs.rsi + 8) = item s 1 :=
      st.value e.valid 8 (by decide : 8+8 ≤ 32)
    rw [byteView_read64]
    change ({s.regs with rsp := (buffers b d s).pack, rax := (byteView t.mem).read64 (s.regs.rsi + 8)} : Regs) = _
    rw [eq]
  · exact (congrArg byteView mem).trans h.mem

theorem pack4 (e : Entry b d s) (h : Progress b d s t 4 15 1 (item s 1) s.regs.rdi) :
    ∃ u, Progress b d s u 5 19 2 (item s 1) s.regs.rdi := by
  have st := h.stable e (by decide)
  have f := fetch_step e 4 (by decide) h.pc h.live st (by
    change operands (⟨.mov .q (.mem {base := some .rdi, disp := 32}) (.reg .rax), 4⟩) t = _
    simp only [operands,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
      Ea.addr,Ea.offset,h.regs,Regs.get]
    simp only [show ∀ x : Val, x + 0 = x by intro x; exact BitVec.add_zero x]
    rfl)
  obtain ⟨regs,mem,pc,live,platform⟩ := putWord t h.live 32
  refine ⟨_, .snoc h.steps f, ?_, live, platform.trans h.platform, ?_, ?_⟩
  · refine pc.trans ?_
    rw [h.pc,BitVec.add_assoc]; rfl
  · refine regs.trans ?_
    rw [h.regs]
  · refine (congrArg byteView mem).trans ?_
    rw [byteView_write64,h.mem,h.regs]; conv => rhs; rw [fill]
    simp only [BitVec.add_assoc]; rfl

theorem pack5 (e : Entry b d s) (h : Progress b d s t 5 19 2 (item s 1) s.regs.rdi) :
    ∃ u, Progress b d s u 6 23 2 (item s 2) s.regs.rdi := by
  have st := h.stable e (by decide)
  have f := fetch_step e 5 (by decide) h.pc h.live st (by
    change operands (⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 16}), 4⟩) t = _
    simp only [operands,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
      Ea.addr,Ea.offset,h.regs,Regs.get]
    simp only [show ∀ x : Val, x + 0 = x by intro x; exact BitVec.add_zero x]
    rfl)
  obtain ⟨regs,mem,pc,live,platform⟩ := loadWord t h.live .rsi 16 4
  refine ⟨_, .snoc h.steps f, ?_, live, platform.trans h.platform, ?_, ?_⟩
  · refine pc.trans ?_
    rw [h.pc,BitVec.add_assoc]; rfl
  · refine regs.trans ?_
    rw [h.regs]
    have eq : (byteView t.mem).read64 (s.regs.rsi + 16) = item s 2 :=
      st.value e.valid 16 (by decide : 16+8 ≤ 32)
    rw [byteView_read64]
    change ({s.regs with rsp := (buffers b d s).pack, rax := (byteView t.mem).read64 (s.regs.rsi + 16)} : Regs) = _
    rw [eq]
  · exact (congrArg byteView mem).trans h.mem

theorem pack6 (e : Entry b d s) (h : Progress b d s t 6 23 2 (item s 2) s.regs.rdi) :
    ∃ u, Progress b d s u 7 27 3 (item s 2) s.regs.rdi := by
  have st := h.stable e (by decide)
  have f := fetch_step e 6 (by decide) h.pc h.live st (by
    change operands (⟨.mov .q (.mem {base := some .rdi, disp := 40}) (.reg .rax), 4⟩) t = _
    simp only [operands,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
      Ea.addr,Ea.offset,h.regs,Regs.get]
    simp only [show ∀ x : Val, x + 0 = x by intro x; exact BitVec.add_zero x]
    rfl)
  obtain ⟨regs,mem,pc,live,platform⟩ := putWord t h.live 40
  refine ⟨_, .snoc h.steps f, ?_, live, platform.trans h.platform, ?_, ?_⟩
  · refine pc.trans ?_
    rw [h.pc,BitVec.add_assoc]; rfl
  · refine regs.trans ?_
    rw [h.regs]
  · refine (congrArg byteView mem).trans ?_
    rw [byteView_write64,h.mem,h.regs]; conv => rhs; rw [fill]
    simp only [BitVec.add_assoc]; rfl

theorem pack7 (e : Entry b d s) (h : Progress b d s t 7 27 3 (item s 2) s.regs.rdi) :
    ∃ u, Progress b d s u 8 31 3 (item s 3) s.regs.rdi := by
  have st := h.stable e (by decide)
  have f := fetch_step e 7 (by decide) h.pc h.live st (by
    change operands (⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 24}), 4⟩) t = _
    simp only [operands,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
      Ea.addr,Ea.offset,h.regs,Regs.get]
    simp only [show ∀ x : Val, x + 0 = x by intro x; exact BitVec.add_zero x]
    rfl)
  obtain ⟨regs,mem,pc,live,platform⟩ := loadWord t h.live .rsi 24 4
  refine ⟨_, .snoc h.steps f, ?_, live, platform.trans h.platform, ?_, ?_⟩
  · refine pc.trans ?_
    rw [h.pc,BitVec.add_assoc]; rfl
  · refine regs.trans ?_
    rw [h.regs]
    have eq : (byteView t.mem).read64 (s.regs.rsi + 24) = item s 3 :=
      st.value e.valid 24 (by decide : 24+8 ≤ 32)
    rw [byteView_read64]
    change ({s.regs with rsp := (buffers b d s).pack, rax := (byteView t.mem).read64 (s.regs.rsi + 24)} : Regs) = _
    rw [eq]
  · exact (congrArg byteView mem).trans h.mem

theorem pack8 (e : Entry b d s) (h : Progress b d s t 8 31 3 (item s 3) s.regs.rdi) :
    ∃ u, Progress b d s u 9 35 4 (item s 3) s.regs.rdi := by
  have st := h.stable e (by decide)
  have f := fetch_step e 8 (by decide) h.pc h.live st (by
    change operands (⟨.mov .q (.mem {base := some .rdi, disp := 48}) (.reg .rax), 4⟩) t = _
    simp only [operands,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
      Ea.addr,Ea.offset,h.regs,Regs.get]
    simp only [show ∀ x : Val, x + 0 = x by intro x; exact BitVec.add_zero x]
    rfl)
  obtain ⟨regs,mem,pc,live,platform⟩ := putWord t h.live 48
  refine ⟨_, .snoc h.steps f, ?_, live, platform.trans h.platform, ?_, ?_⟩
  · refine pc.trans ?_
    rw [h.pc,BitVec.add_assoc]; rfl
  · refine regs.trans ?_
    rw [h.regs]
  · refine (congrArg byteView mem).trans ?_
    rw [byteView_write64,h.mem,h.regs]; conv => rhs; rw [fill]
    simp only [BitVec.add_assoc]; rfl


end Libp2p.NsMixHash.X86_64
