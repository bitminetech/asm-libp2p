import Proofs.RandomBlockX86_64Steps

namespace Libp2p.RandomBlock.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64 byteView_write64 platformState savedReg)
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

variable {b : Val} {d : Relocation} {s t : Cpu}

def item (s : Cpu) := lane (byteView s.mem) s.regs.rdi

structure Progress (b : Val) (d : Relocation) (s t : Cpu) (i offset n : Nat) (a p : Val) : Prop where
  steps : Segment b d (buffers b d s) 0 s i t
  pc : t.rip = b + word offset
  live : t.ms = none
  platform : platformState t = platformState s
  regs : t.regs = {s.regs with rsp := (buffers b d s).pack, rax := a, rdi := p}
  mem : byteView t.mem =
    if n = 9 then commit (buffers b d s) (byteView s.mem) (fill (item s) (buffers b d s).pack (byteView s.mem) 8)
    else fill (item s) (buffers b d s).pack (byteView s.mem) n

theorem Progress.stable {i o n : Nat} {a p : Val} (h : Progress b d s t i o n a p)
    (e : Entry b d s) (ok : n ≤ 8) :
    Stable (buffers b d s) (byteView s.mem) (byteView t.mem) := by
  rw [h.mem, if_neg (by omega)]
  exact (Stable.refl _ _).fillStable e.valid _ _ ok

theorem Progress.changed {i o n : Nat} {a p : Val} (h : Progress b d s t i o n a p)
    (e : Entry b d s) (ok : n = 9) :
    Rest (buffers b d s) (byteView s.mem) (byteView t.mem) := by
  rw [h.mem, if_pos ok]
  exact ((Stable.refl _ _).fillStable e.valid _ 8 (by decide)).update e.valid

theorem beginPack (e : Entry b d s) :
    ∃ t, Progress b d s t 1 4 0 s.regs.rax s.regs.rdi := by
  have f := fetch_step e 0 (by decide) (by simpa [show offsets[0]! = 0 by rfl, word] using e.pc)
    e.live (Stable.refl _ _).rest (by rfl)
  obtain ⟨regs,mem,pc,live,platform⟩ := reserve s e.live
  refine ⟨_, .snoc .start f, ?_, live, platform, regs, ?_⟩
  · exact pc.trans (congrArg (· + 4) e.pc)
  · exact congrArg byteView mem

theorem pack1 (e : Entry b d s) (h : Progress b d s t 1 4 0 s.regs.rax s.regs.rdi) :
    ∃ u, Progress b d s u 2 12 1 s.regs.rax s.regs.rdi := by
  have st := h.stable e (by decide)
  have f := fetch_step e 1 (by decide) h.pc h.live st.rest (by
    change operands (⟨.mov .q (.mem {base := some .rsp, disp := 0}) (.imm 64), 8⟩) t = _
    simp only [operands,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
      Ea.addr,Ea.offset,h.regs,Regs.get]
    change _ = some [Crypto.ARM64.Imported.DataAccess.mk true ((buffers b d s).pack + 0) 8]
    simp only [show ∀ x : Val, x + 0 = x by intro x; exact BitVec.add_zero x]
    rfl)
  obtain ⟨regs,mem,pc,live,platform⟩ := putImmediate t h.live 0 64 8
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
  have f := fetch_step e 2 (by decide) h.pc h.live st.rest (by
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
  have f := fetch_step e 3 (by decide) h.pc h.live st.rest (by
    change operands (⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.imm 40), 9⟩) t = _
    simp only [operands,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
      Ea.addr,Ea.offset,h.regs,Regs.get]
    simp only [show ∀ x : Val, x + 0 = x by intro x; exact BitVec.add_zero x]
    rfl)
  obtain ⟨regs,mem,pc,live,platform⟩ := putImmediate t h.live 16 40 9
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
  have f := fetch_step e 4 (by decide) h.pc h.live st.rest (by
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
    have eq : (byteView t.mem).read64 (s.regs.rdi + 0) = item s 3 :=
      st.value e.valid.drbg e.valid.stackDrbg 0 (by decide : 0+8 ≤ 40)
    rw [byteView_read64]
    change ({s.regs with rsp := (buffers b d s).pack, rax := (byteView t.mem).read64 (s.regs.rdi + 0)} : Regs) = _
    rw [eq]
  · exact (congrArg byteView mem).trans h.mem

theorem pack5 (e : Entry b d s) (h : Progress b d s t 5 33 3 (item s 3) s.regs.rdi) :
    ∃ u, Progress b d s u 6 38 4 (item s 3) s.regs.rdi := by
  have st := h.stable e (by decide)
  have f := fetch_step e 5 (by decide) h.pc h.live st.rest (by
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
  have f := fetch_step e 6 (by decide) h.pc h.live st.rest (by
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
    have eq : (byteView t.mem).read64 (s.regs.rdi + 8) = item s 4 :=
      st.value e.valid.drbg e.valid.stackDrbg 8 (by decide : 8+8 ≤ 40)
    rw [byteView_read64]
    change ({s.regs with rsp := (buffers b d s).pack, rax := (byteView t.mem).read64 (s.regs.rdi + 8)} : Regs) = _
    rw [eq]
  · exact (congrArg byteView mem).trans h.mem

theorem pack7 (e : Entry b d s) (h : Progress b d s t 7 42 4 (item s 4) s.regs.rdi) :
    ∃ u, Progress b d s u 8 47 5 (item s 4) s.regs.rdi := by
  have st := h.stable e (by decide)
  have f := fetch_step e 7 (by decide) h.pc h.live st.rest (by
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
  have f := fetch_step e 8 (by decide) h.pc h.live st.rest (by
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
    have eq : (byteView t.mem).read64 (s.regs.rdi + 16) = item s 5 :=
      st.value e.valid.drbg e.valid.stackDrbg 16 (by decide : 16+8 ≤ 40)
    rw [byteView_read64]
    change ({s.regs with rsp := (buffers b d s).pack, rax := (byteView t.mem).read64 (s.regs.rdi + 16)} : Regs) = _
    rw [eq]
  · exact (congrArg byteView mem).trans h.mem

theorem pack9 (e : Entry b d s) (h : Progress b d s t 9 51 5 (item s 5) s.regs.rdi) :
    ∃ u, Progress b d s u 10 56 6 (item s 5) s.regs.rdi := by
  have st := h.stable e (by decide)
  have f := fetch_step e 9 (by decide) h.pc h.live st.rest (by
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
  have f := fetch_step e 10 (by decide) h.pc h.live st.rest (by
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
    have eq : (byteView t.mem).read64 (s.regs.rdi + 24) = item s 6 :=
      st.value e.valid.drbg e.valid.stackDrbg 24 (by decide : 24+8 ≤ 40)
    rw [byteView_read64]
    change ({s.regs with rsp := (buffers b d s).pack, rax := (byteView t.mem).read64 (s.regs.rdi + 24)} : Regs) = _
    rw [eq]
  · exact (congrArg byteView mem).trans h.mem

theorem pack11 (e : Entry b d s) (h : Progress b d s t 11 60 6 (item s 6) s.regs.rdi) :
    ∃ u, Progress b d s u 12 65 7 (item s 6) s.regs.rdi := by
  have st := h.stable e (by decide)
  have f := fetch_step e 11 (by decide) h.pc h.live st.rest (by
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
    ∃ u, Progress b d s u 13 69 7 (item s 7) s.regs.rdi := by
  have st := h.stable e (by decide)
  have f := fetch_step e 12 (by decide) h.pc h.live st.rest (by
    change operands (⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 32}), 4⟩) t = _
    simp only [operands,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
      Ea.addr,Ea.offset,h.regs,Regs.get]
    simp only [show ∀ x : Val, x + 0 = x by intro x; exact BitVec.add_zero x]
    rfl)
  obtain ⟨regs,mem,pc,live,platform⟩ := loadWord t h.live .rdi 32 4
  refine ⟨_, .snoc h.steps f, ?_, live, platform.trans h.platform, ?_, ?_⟩
  · refine pc.trans ?_
    rw [h.pc,BitVec.add_assoc]; rfl
  · refine regs.trans ?_
    rw [h.regs]
    have eq : (byteView t.mem).read64 (s.regs.rdi + 32) = item s 7 :=
      st.value e.valid.drbg e.valid.stackDrbg 32 (by decide : 32+8 ≤ 40)
    rw [byteView_read64]
    change ({s.regs with rsp := (buffers b d s).pack, rax := (byteView t.mem).read64 (s.regs.rdi + 32)} : Regs) = _
    rw [eq]
  · exact (congrArg byteView mem).trans h.mem

theorem pack13 (e : Entry b d s) (h : Progress b d s t 13 69 7 (item s 7) s.regs.rdi) :
    ∃ u, Progress b d s u 14 74 8 (item s 7) s.regs.rdi := by
  have st := h.stable e (by decide)
  have f := fetch_step e 13 (by decide) h.pc h.live st.rest (by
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

theorem pack14 (e : Entry b d s) (h : Progress b d s t 14 74 8 (item s 7) s.regs.rdi) :
    ∃ u, Progress b d s u 15 78 8 (item s 7 + 1) s.regs.rdi := by
  have st := h.stable e (by decide)
  have f := fetch_step e 14 (by decide) h.pc h.live st.rest (by
    rfl)
  obtain ⟨regs,mem,pc,live,platform⟩ := increment t h.live
  refine ⟨_, .snoc h.steps f, ?_, live, platform.trans h.platform, ?_, ?_⟩
  · refine pc.trans ?_
    rw [h.pc,BitVec.add_assoc]; rfl
  · refine regs.trans ?_
    rw [h.regs]
  · exact (congrArg byteView mem).trans h.mem

theorem pack15 (e : Entry b d s) (h : Progress b d s t 15 78 8 (item s 7 + 1) s.regs.rdi) :
    ∃ u, Progress b d s u 16 82 9 (item s 7 + 1) s.regs.rdi := by
  have st := h.stable e (by decide)
  have f := fetch_step e 15 (by decide) h.pc h.live st.rest (by
    change operands (⟨.mov .q (.mem {base := some .rdi, disp := 32}) (.reg .rax), 4⟩) t = _
    simp only [operands,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
      Ea.addr,Ea.offset,h.regs,Regs.get]
    simp only [show ∀ x : Val, x + 0 = x by intro x; exact BitVec.add_zero x]
    rfl)
  obtain ⟨regs,mem,pc,live,platform⟩ := putCount t h.live 32
  refine ⟨_, .snoc h.steps f, ?_, live, platform.trans h.platform, ?_, ?_⟩
  · refine pc.trans ?_
    rw [h.pc,BitVec.add_assoc]; rfl
  · refine regs.trans ?_
    rw [h.regs]
  · refine (congrArg byteView mem).trans ?_
    rw [byteView_write64,h.mem,h.regs]; rfl

theorem pack16 (e : Entry b d s) (h : Progress b d s t 16 82 9 (item s 7 + 1) s.regs.rdi) :
    ∃ u, Progress b d s u 17 85 9 (item s 7 + 1) (buffers b d s).pack := by
  have st := h.changed e (by decide)
  have f := fetch_step e 16 (by decide) h.pc h.live st (by
    rfl)
  obtain ⟨regs,mem,pc,live,platform⟩ := pointToFrame t h.live
  refine ⟨_, .snoc h.steps f, ?_, live, platform.trans h.platform, ?_, ?_⟩
  · refine pc.trans ?_
    rw [h.pc,BitVec.add_assoc]; rfl
  · refine regs.trans ?_
    rw [h.regs]
  · exact (congrArg byteView mem).trans h.mem


end Libp2p.RandomBlock.X86_64
