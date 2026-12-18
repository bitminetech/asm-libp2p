import Proofs.ReseedX86_64Steps

namespace Libp2p.Reseed.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64 byteView_write64 platformState savedReg)
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

variable {b : Val} {d : Relocation} {s t : Cpu}

def item (s : Cpu) := lane (byteView s.mem) s.regs.rsi s.regs.rdi

structure Progress (b : Val) (d : Relocation) (s t : Cpu) (i offset n : Nat) (a p : Val) : Prop where
  steps : Segment b d (buffers b d s) 0 s i t
  pc : t.rip = b + word offset
  live : t.ms = none
  platform : platformState t = platformState s
  regs : t.regs = {s.regs with rsp := (buffers b d s).pack, rax := a, rdi := p}
  mem : byteView t.mem = fill (item s) (buffers b d s).pack (byteView s.mem) n

theorem Progress.stable {i o n : Nat} {a p : Val} (h : Progress b d s t i o n a p)
    (e : Entry b d s) (ok : n ≤ 11) :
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
    ∃ u, Progress b d s u 2 12 1 s.regs.rax s.regs.rdi := by
  have st := h.stable e (by decide)
  have f := fetch_step e 1 (by decide) h.pc h.live st (by
    change operands (⟨.mov .q (.mem {base := some .rsp, disp := 0}) (.imm 88), 8⟩) t = _
    simp only [operands,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
      Ea.addr,Ea.offset,h.regs,Regs.get]
    change _ = some [Crypto.ARM64.Imported.DataAccess.mk true ((buffers b d s).pack + 0) 8]
    simp only [show ∀ x : Val, x + 0 = x by intro x; exact BitVec.add_zero x]
    rfl)
  obtain ⟨regs,mem,pc,live,platform⟩ := putImmediate t h.live 0 88 8
  refine ⟨_, .snoc h.steps f, ?_, live, platform.trans h.platform, ?_, ?_⟩
  · refine pc.trans ?_
    rw [h.pc,BitVec.add_assoc]; rfl
  · refine regs.trans ?_
    rw [h.regs]
  · refine (congrArg byteView mem).trans ?_
    rw [byteView_write64,h.mem,h.regs]; rfl

theorem pack2 (e : Entry b d s) (h : Progress b d s t 2 12 1 s.regs.rax s.regs.rdi) :
    ∃ u, Progress b d s u 3 21 2 s.regs.rax s.regs.rdi := by
  have st := h.stable e (by decide)
  have f := fetch_step e 2 (by decide) h.pc h.live st (by
    change operands (⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.imm 24), 9⟩) t = _
    simp only [operands,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
      Ea.addr,Ea.offset,h.regs,Regs.get]
    simp only [show ∀ x : Val, x + 0 = x by intro x; exact BitVec.add_zero x]
    rfl)
  obtain ⟨regs,mem,pc,live,platform⟩ := putImmediate t h.live 8 24 9
  refine ⟨_, .snoc h.steps f, ?_, live, platform.trans h.platform, ?_, ?_⟩
  · refine pc.trans ?_
    rw [h.pc,BitVec.add_assoc]; rfl
  · refine regs.trans ?_
    rw [h.regs]
  · refine (congrArg byteView mem).trans ?_
    rw [byteView_write64,h.mem,h.regs]; rfl

theorem pack3 (e : Entry b d s) (h : Progress b d s t 3 21 2 s.regs.rax s.regs.rdi) :
    ∃ u, Progress b d s u 4 30 3 s.regs.rax s.regs.rdi := by
  have st := h.stable e (by decide)
  have f := fetch_step e 3 (by decide) h.pc h.live st (by
    change operands (⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.imm 64), 9⟩) t = _
    simp only [operands,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
      Ea.addr,Ea.offset,h.regs,Regs.get]
    simp only [show ∀ x : Val, x + 0 = x by intro x; exact BitVec.add_zero x]
    rfl)
  obtain ⟨regs,mem,pc,live,platform⟩ := putImmediate t h.live 16 64 9
  refine ⟨_, .snoc h.steps f, ?_, live, platform.trans h.platform, ?_, ?_⟩
  · refine pc.trans ?_
    rw [h.pc,BitVec.add_assoc]; rfl
  · refine regs.trans ?_
    rw [h.regs]
  · refine (congrArg byteView mem).trans ?_
    rw [byteView_write64,h.mem,h.regs]; rfl

theorem pack4 (e : Entry b d s) (h : Progress b d s t 4 30 3 s.regs.rax s.regs.rdi) :
    ∃ u, Progress b d s u 5 33 3 (item s 3) s.regs.rdi := by
  have st := h.stable e (by decide)
  have f := fetch_step e 4 (by decide) h.pc h.live st (by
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
    have eq : (byteView t.mem).read64 (s.regs.rsi + 0) = item s 3 :=
      st.value e.valid.key e.valid.stackKey 0 (by decide : 0+8 ≤ 32)
    rw [byteView_read64]
    change ({s.regs with rsp := (buffers b d s).pack, rax := (byteView t.mem).read64 (s.regs.rsi + 0)} : Regs) = _
    rw [eq]
  · exact (congrArg byteView mem).trans h.mem

theorem pack5 (e : Entry b d s) (h : Progress b d s t 5 33 3 (item s 3) s.regs.rdi) :
    ∃ u, Progress b d s u 6 38 4 (item s 3) s.regs.rdi := by
  have st := h.stable e (by decide)
  have f := fetch_step e 5 (by decide) h.pc h.live st (by
    change operands (⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rax), 5⟩) t = _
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
    rw [byteView_write64,h.mem,h.regs]; rfl

theorem pack6 (e : Entry b d s) (h : Progress b d s t 6 38 4 (item s 3) s.regs.rdi) :
    ∃ u, Progress b d s u 7 42 4 (item s 4) s.regs.rdi := by
  have st := h.stable e (by decide)
  have f := fetch_step e 6 (by decide) h.pc h.live st (by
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
    have eq : (byteView t.mem).read64 (s.regs.rsi + 8) = item s 4 :=
      st.value e.valid.key e.valid.stackKey 8 (by decide : 8+8 ≤ 32)
    rw [byteView_read64]
    change ({s.regs with rsp := (buffers b d s).pack, rax := (byteView t.mem).read64 (s.regs.rsi + 8)} : Regs) = _
    rw [eq]
  · exact (congrArg byteView mem).trans h.mem

theorem pack7 (e : Entry b d s) (h : Progress b d s t 7 42 4 (item s 4) s.regs.rdi) :
    ∃ u, Progress b d s u 8 47 5 (item s 4) s.regs.rdi := by
  have st := h.stable e (by decide)
  have f := fetch_step e 7 (by decide) h.pc h.live st (by
    change operands (⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩) t = _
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
    rw [byteView_write64,h.mem,h.regs]; rfl

theorem pack8 (e : Entry b d s) (h : Progress b d s t 8 47 5 (item s 4) s.regs.rdi) :
    ∃ u, Progress b d s u 9 51 5 (item s 5) s.regs.rdi := by
  have st := h.stable e (by decide)
  have f := fetch_step e 8 (by decide) h.pc h.live st (by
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
    have eq : (byteView t.mem).read64 (s.regs.rsi + 16) = item s 5 :=
      st.value e.valid.key e.valid.stackKey 16 (by decide : 16+8 ≤ 32)
    rw [byteView_read64]
    change ({s.regs with rsp := (buffers b d s).pack, rax := (byteView t.mem).read64 (s.regs.rsi + 16)} : Regs) = _
    rw [eq]
  · exact (congrArg byteView mem).trans h.mem

theorem pack9 (e : Entry b d s) (h : Progress b d s t 9 51 5 (item s 5) s.regs.rdi) :
    ∃ u, Progress b d s u 10 56 6 (item s 5) s.regs.rdi := by
  have st := h.stable e (by decide)
  have f := fetch_step e 9 (by decide) h.pc h.live st (by
    change operands (⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rax), 5⟩) t = _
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
    rw [byteView_write64,h.mem,h.regs]; rfl

theorem pack10 (e : Entry b d s) (h : Progress b d s t 10 56 6 (item s 5) s.regs.rdi) :
    ∃ u, Progress b d s u 11 60 6 (item s 6) s.regs.rdi := by
  have st := h.stable e (by decide)
  have f := fetch_step e 10 (by decide) h.pc h.live st (by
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
    have eq : (byteView t.mem).read64 (s.regs.rsi + 24) = item s 6 :=
      st.value e.valid.key e.valid.stackKey 24 (by decide : 24+8 ≤ 32)
    rw [byteView_read64]
    change ({s.regs with rsp := (buffers b d s).pack, rax := (byteView t.mem).read64 (s.regs.rsi + 24)} : Regs) = _
    rw [eq]
  · exact (congrArg byteView mem).trans h.mem

theorem pack11 (e : Entry b d s) (h : Progress b d s t 11 60 6 (item s 6) s.regs.rdi) :
    ∃ u, Progress b d s u 12 65 7 (item s 6) s.regs.rdi := by
  have st := h.stable e (by decide)
  have f := fetch_step e 11 (by decide) h.pc h.live st (by
    change operands (⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rax), 5⟩) t = _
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
    rw [byteView_write64,h.mem,h.regs]; rfl

theorem pack12 (e : Entry b d s) (h : Progress b d s t 12 65 7 (item s 6) s.regs.rdi) :
    ∃ u, Progress b d s u 13 68 7 (item s 7) s.regs.rdi := by
  have st := h.stable e (by decide)
  have f := fetch_step e 12 (by decide) h.pc h.live st (by
    change operands (⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 0}), 3⟩) t = _
    simp only [operands,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
      Ea.addr,Ea.offset,h.regs,Regs.get]
    change _ = some [Crypto.ARM64.Imported.DataAccess.mk false (s.regs.rdi + 0) 8]
    simp only [show ∀ x : Val, x + 0 = x by intro x; exact BitVec.add_zero x]
    rfl)
  obtain ⟨regs,mem,pc,live,platform⟩ := loadWord t h.live .rdi 0 3
  refine ⟨_, .snoc h.steps f, ?_, live, platform.trans h.platform, ?_, ?_⟩
  · refine pc.trans ?_
    rw [h.pc,BitVec.add_assoc]; rfl
  · refine regs.trans ?_
    rw [h.regs]
    have eq : (byteView t.mem).read64 (s.regs.rdi + 0) = item s 7 :=
      st.value e.valid.entropy e.valid.stackEntropy 0 (by decide : 0+8 ≤ 32)
    rw [byteView_read64]
    change ({s.regs with rsp := (buffers b d s).pack, rax := (byteView t.mem).read64 (s.regs.rdi + 0)} : Regs) = _
    rw [eq]
  · exact (congrArg byteView mem).trans h.mem

theorem pack13 (e : Entry b d s) (h : Progress b d s t 13 68 7 (item s 7) s.regs.rdi) :
    ∃ u, Progress b d s u 14 73 8 (item s 7) s.regs.rdi := by
  have st := h.stable e (by decide)
  have f := fetch_step e 13 (by decide) h.pc h.live st (by
    change operands (⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rax), 5⟩) t = _
    simp only [operands,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
      Ea.addr,Ea.offset,h.regs,Regs.get]
    simp only [show ∀ x : Val, x + 0 = x by intro x; exact BitVec.add_zero x]
    rfl)
  obtain ⟨regs,mem,pc,live,platform⟩ := putWord t h.live 56
  refine ⟨_, .snoc h.steps f, ?_, live, platform.trans h.platform, ?_, ?_⟩
  · refine pc.trans ?_
    rw [h.pc,BitVec.add_assoc]; rfl
  · refine regs.trans ?_
    rw [h.regs]
  · refine (congrArg byteView mem).trans ?_
    rw [byteView_write64,h.mem,h.regs]; rfl

theorem pack14 (e : Entry b d s) (h : Progress b d s t 14 73 8 (item s 7) s.regs.rdi) :
    ∃ u, Progress b d s u 15 77 8 (item s 8) s.regs.rdi := by
  have st := h.stable e (by decide)
  have f := fetch_step e 14 (by decide) h.pc h.live st (by
    change operands (⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 8}), 4⟩) t = _
    simp only [operands,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
      Ea.addr,Ea.offset,h.regs,Regs.get]
    simp only [show ∀ x : Val, x + 0 = x by intro x; exact BitVec.add_zero x]
    rfl)
  obtain ⟨regs,mem,pc,live,platform⟩ := loadWord t h.live .rdi 8 4
  refine ⟨_, .snoc h.steps f, ?_, live, platform.trans h.platform, ?_, ?_⟩
  · refine pc.trans ?_
    rw [h.pc,BitVec.add_assoc]; rfl
  · refine regs.trans ?_
    rw [h.regs]
    have eq : (byteView t.mem).read64 (s.regs.rdi + 8) = item s 8 :=
      st.value e.valid.entropy e.valid.stackEntropy 8 (by decide : 8+8 ≤ 32)
    rw [byteView_read64]
    change ({s.regs with rsp := (buffers b d s).pack, rax := (byteView t.mem).read64 (s.regs.rdi + 8)} : Regs) = _
    rw [eq]
  · exact (congrArg byteView mem).trans h.mem

theorem pack15 (e : Entry b d s) (h : Progress b d s t 15 77 8 (item s 8) s.regs.rdi) :
    ∃ u, Progress b d s u 16 82 9 (item s 8) s.regs.rdi := by
  have st := h.stable e (by decide)
  have f := fetch_step e 15 (by decide) h.pc h.live st (by
    change operands (⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rax), 5⟩) t = _
    simp only [operands,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
      Ea.addr,Ea.offset,h.regs,Regs.get]
    simp only [show ∀ x : Val, x + 0 = x by intro x; exact BitVec.add_zero x]
    rfl)
  obtain ⟨regs,mem,pc,live,platform⟩ := putWord t h.live 64
  refine ⟨_, .snoc h.steps f, ?_, live, platform.trans h.platform, ?_, ?_⟩
  · refine pc.trans ?_
    rw [h.pc,BitVec.add_assoc]; rfl
  · refine regs.trans ?_
    rw [h.regs]
  · refine (congrArg byteView mem).trans ?_
    rw [byteView_write64,h.mem,h.regs]; rfl

theorem pack16 (e : Entry b d s) (h : Progress b d s t 16 82 9 (item s 8) s.regs.rdi) :
    ∃ u, Progress b d s u 17 86 9 (item s 9) s.regs.rdi := by
  have st := h.stable e (by decide)
  have f := fetch_step e 16 (by decide) h.pc h.live st (by
    change operands (⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 16}), 4⟩) t = _
    simp only [operands,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
      Ea.addr,Ea.offset,h.regs,Regs.get]
    simp only [show ∀ x : Val, x + 0 = x by intro x; exact BitVec.add_zero x]
    rfl)
  obtain ⟨regs,mem,pc,live,platform⟩ := loadWord t h.live .rdi 16 4
  refine ⟨_, .snoc h.steps f, ?_, live, platform.trans h.platform, ?_, ?_⟩
  · refine pc.trans ?_
    rw [h.pc,BitVec.add_assoc]; rfl
  · refine regs.trans ?_
    rw [h.regs]
    have eq : (byteView t.mem).read64 (s.regs.rdi + 16) = item s 9 :=
      st.value e.valid.entropy e.valid.stackEntropy 16 (by decide : 16+8 ≤ 32)
    rw [byteView_read64]
    change ({s.regs with rsp := (buffers b d s).pack, rax := (byteView t.mem).read64 (s.regs.rdi + 16)} : Regs) = _
    rw [eq]
  · exact (congrArg byteView mem).trans h.mem

theorem pack17 (e : Entry b d s) (h : Progress b d s t 17 86 9 (item s 9) s.regs.rdi) :
    ∃ u, Progress b d s u 18 91 10 (item s 9) s.regs.rdi := by
  have st := h.stable e (by decide)
  have f := fetch_step e 17 (by decide) h.pc h.live st (by
    change operands (⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rax), 5⟩) t = _
    simp only [operands,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
      Ea.addr,Ea.offset,h.regs,Regs.get]
    simp only [show ∀ x : Val, x + 0 = x by intro x; exact BitVec.add_zero x]
    rfl)
  obtain ⟨regs,mem,pc,live,platform⟩ := putWord t h.live 72
  refine ⟨_, .snoc h.steps f, ?_, live, platform.trans h.platform, ?_, ?_⟩
  · refine pc.trans ?_
    rw [h.pc,BitVec.add_assoc]; rfl
  · refine regs.trans ?_
    rw [h.regs]
  · refine (congrArg byteView mem).trans ?_
    rw [byteView_write64,h.mem,h.regs]; rfl

theorem pack18 (e : Entry b d s) (h : Progress b d s t 18 91 10 (item s 9) s.regs.rdi) :
    ∃ u, Progress b d s u 19 95 10 (item s 10) s.regs.rdi := by
  have st := h.stable e (by decide)
  have f := fetch_step e 18 (by decide) h.pc h.live st (by
    change operands (⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 24}), 4⟩) t = _
    simp only [operands,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
      Ea.addr,Ea.offset,h.regs,Regs.get]
    simp only [show ∀ x : Val, x + 0 = x by intro x; exact BitVec.add_zero x]
    rfl)
  obtain ⟨regs,mem,pc,live,platform⟩ := loadWord t h.live .rdi 24 4
  refine ⟨_, .snoc h.steps f, ?_, live, platform.trans h.platform, ?_, ?_⟩
  · refine pc.trans ?_
    rw [h.pc,BitVec.add_assoc]; rfl
  · refine regs.trans ?_
    rw [h.regs]
    have eq : (byteView t.mem).read64 (s.regs.rdi + 24) = item s 10 :=
      st.value e.valid.entropy e.valid.stackEntropy 24 (by decide : 24+8 ≤ 32)
    rw [byteView_read64]
    change ({s.regs with rsp := (buffers b d s).pack, rax := (byteView t.mem).read64 (s.regs.rdi + 24)} : Regs) = _
    rw [eq]
  · exact (congrArg byteView mem).trans h.mem

theorem pack19 (e : Entry b d s) (h : Progress b d s t 19 95 10 (item s 10) s.regs.rdi) :
    ∃ u, Progress b d s u 20 100 11 (item s 10) s.regs.rdi := by
  have st := h.stable e (by decide)
  have f := fetch_step e 19 (by decide) h.pc h.live st (by
    change operands (⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .rax), 5⟩) t = _
    simp only [operands,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
      Ea.addr,Ea.offset,h.regs,Regs.get]
    simp only [show ∀ x : Val, x + 0 = x by intro x; exact BitVec.add_zero x]
    rfl)
  obtain ⟨regs,mem,pc,live,platform⟩ := putWord t h.live 80
  refine ⟨_, .snoc h.steps f, ?_, live, platform.trans h.platform, ?_, ?_⟩
  · refine pc.trans ?_
    rw [h.pc,BitVec.add_assoc]; rfl
  · refine regs.trans ?_
    rw [h.regs]
  · refine (congrArg byteView mem).trans ?_
    rw [byteView_write64,h.mem,h.regs]; rfl

theorem pack20 (e : Entry b d s) (h : Progress b d s t 20 100 11 (item s 10) s.regs.rdi) :
    ∃ u, Progress b d s u 21 103 11 (item s 10) (buffers b d s).pack := by
  have st := h.stable e (by decide)
  have f := fetch_step e 20 (by decide) h.pc h.live st (by
    rfl)
  obtain ⟨regs,mem,pc,live,platform⟩ := pointToFrame t h.live
  refine ⟨_, .snoc h.steps f, ?_, live, platform.trans h.platform, ?_, ?_⟩
  · refine pc.trans ?_
    rw [h.pc,BitVec.add_assoc]; rfl
  · refine regs.trans ?_
    rw [h.regs]
  · exact (congrArg byteView mem).trans h.mem


end Libp2p.Reseed.X86_64
