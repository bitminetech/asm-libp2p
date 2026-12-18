import Proofs.PeerIdProtoX86_64Steps

namespace Libp2p.PeerIdProto.X86_64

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
  regs : t.regs = {s.regs with rsp := (buffers b d s).pack, rax := a, rsi := p}
  mem : byteView t.mem = fill (item s) (buffers b d s).dst (byteView s.mem) n

theorem Progress.stable {i o n : Nat} {a p : Val} (h : Progress b d s t i o n a p)
    (e : Entry b d s) (ok : n ≤ 7) :
    Stable (buffers b d s) (byteView s.mem) (byteView t.mem) := by
  rw [h.mem]
  exact (Stable.refl _ _).fillStable e.valid _ _ ok

theorem beginPack (e : Entry b d s) :
    ∃ t, Progress b d s t 1 4 0 s.regs.rax s.regs.rsi := by
  have f := fetch_step e 0 (by decide) (by simpa [show offsets[0]! = 0 by rfl, word] using e.pc)
    e.live (Stable.refl _ _) (by rfl)
  obtain ⟨regs,mem,pc,live,platform⟩ := reserve s e.live
  refine ⟨_, .snoc .start f, ?_, live, platform, regs, ?_⟩
  · exact pc.trans (congrArg (· + 4) e.pc)
  · exact congrArg byteView mem

structure Long (b : Val) (d : Relocation) (s t : Cpu) (i offset n : Nat) (a p : Val) : Prop where
  steps : ∃ start, Segment b d (buffers b d s) 0 s 4 start ∧ Segment b d (buffers b d s) 20 start i t
  pc : t.rip = b + word offset
  live : t.ms = none
  platform : platformState t = platformState s
  regs : t.regs = {s.regs with rsp := (buffers b d s).pack, rax := a, rsi := p}
  mem : byteView t.mem = fill (fun _ => tag) (buffers b d s).dst (byteView s.mem) n

theorem Long.stable {i o n : Nat} {a p : Val} (h : Long b d s t i o n a p)
    (e : Entry b d s) (ok : n ≤ 7) :
    Stable (buffers b d s) (byteView s.mem) (byteView t.mem) := by
  rw [h.mem]
  exact (Stable.refl _ _).fillStable e.valid _ _ ok

def count (s : Cpu) := (byteView s.mem).read64 (s.regs.rdi+16)

set_option linter.unusedSimpArgs false
theorem pack1 (e : Entry b d s) (h : Progress b d s t 1 4 0 s.regs.rax s.regs.rsi) :
    ∃ u, Progress b d s u 2 8 0 (count s) s.regs.rsi := by
  have st := h.stable e (by decide)
  have f := fetch_step e 1 (by decide) h.pc h.live st (by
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
    have eq : (byteView t.mem).read64 (s.regs.rdi + 16) = count s :=
      st.value e.valid 16 (by decide)
    rw [byteView_read64]
    change ({s.regs with rsp := (buffers b d s).pack, rax := (byteView t.mem).read64 (s.regs.rdi + 16)} : Regs) = _
    rw [eq]
  · exact (congrArg byteView mem).trans h.mem

theorem pack2 (e : Entry b d s) (h : Progress b d s t 2 8 0 (count s) s.regs.rsi) :
    ∃ u, Progress b d s u 3 12 0 (count s) s.regs.rsi ∧ Cc.eval .a u.flags = decide (42 < (count s).toNat) := by
  have f := fetch_step e 2 (by decide) h.pc h.live (h.stable e (by decide)) (by rfl)
  let u := step ⟨.bin .cmp .q (.reg .rax) (.imm 42),4⟩ t
  have hu : u = compare t .rax 42 4 := compare_immediate _ _ _ _ h.live
  refine ⟨u, ⟨.snoc h.steps f,?_,?_,?_,?_,?_⟩,?_⟩ <;> rw [hu]
  · change t.rip + _ = _
    rw [h.pc,BitVec.add_assoc]; rfl
  · exact h.live
  · exact h.platform
  · exact h.regs
  · exact h.mem
  · change Cc.eval .a (Flags.sub .q (t.regs.get .rax) 42 t.flags) = _
    rw [condition_above,h.regs]; rfl

theorem routeProgress (e : Entry b d s) (h : Progress b d s t 3 12 0 (count s) s.regs.rsi)
    (flag : Cc.eval .a t.flags = decide (42 < (count s).toNat))
    (length : (count s).toNat ≤ 42) :
    ∃ u, Progress b d s u 4 14 0 (count s) s.regs.rsi := by
  have f := fetch_step e 3 (by decide) h.pc h.live (h.stable e (by decide)) (by rfl)
  have can : canonical (t.rip+61#64) = true := by
    rw [h.pc,BitVec.add_assoc]
    exact e.textCanonical _ (Crypto.ARM64.Imported.caller_region_contains_offset _ e.valid.wrapper 73 (by decide : 73 < 100))
  obtain ⟨regs,mem,live,plat,pc⟩ := above t h.live can
  refine ⟨_,.snoc h.steps f,?_,live,plat.trans h.platform,regs.trans h.regs,(congrArg byteView mem).trans h.mem⟩
  refine pc.trans ?_
  rw [flag,show decide (42 < (count s).toNat) = false by simp [show ¬42 < (count s).toNat by omega]]
  simp only [Bool.false_eq_true,↓reduceIte,h.pc,BitVec.add_assoc]
  rfl

theorem routeLong (e : Entry b d s) (h : Progress b d s t 3 12 0 (count s) s.regs.rsi)
    (flag : Cc.eval .a t.flags = decide (42 < (count s).toNat))
    (length : 42 < (count s).toNat) :
    ∃ u, Long b d s u 20 73 0 (count s) s.regs.rsi := by
  have f := fetch_step e 3 (by decide) h.pc h.live (h.stable e (by decide)) (by rfl)
  have can : canonical (t.rip+61#64) = true := by
    rw [h.pc,BitVec.add_assoc]
    exact e.textCanonical _ (Crypto.ARM64.Imported.caller_region_contains_offset _ e.valid.wrapper 73 (by decide : 73 < 100))
  obtain ⟨regs,mem,live,plat,pc⟩ := above t h.live can
  refine ⟨_,⟨_,.snoc h.steps f,.start⟩,?_,live,plat.trans h.platform,regs.trans h.regs,(congrArg byteView mem).trans h.mem⟩
  refine pc.trans ?_
  rw [flag,show decide (42 < (count s).toNat) = true by simp [show 42 < (count s).toNat by omega]]
  simp only [Bool.false_eq_true,↓reduceIte,h.pc,BitVec.add_assoc]
  rfl

theorem pack4 (e : Entry b d s) (h : Progress b d s t 4 14 0 (count s) s.regs.rsi) :
    ∃ u, Progress b d s u 5 18 0 (item s 0) s.regs.rsi := by
  have st := h.stable e (by decide)
  have f := fetch_step e 4 (by decide) h.pc h.live st (by
    rfl)
  obtain ⟨regs,mem,pc,live,platform⟩ := effect4 t h.live
  refine ⟨_, .snoc h.steps f, ?_, live, platform.trans h.platform, ?_, ?_⟩
  · refine pc.trans ?_
    rw [h.pc,BitVec.add_assoc]; rfl
  · refine regs.trans ?_
    rw [h.regs]
    rfl
  · exact (congrArg byteView mem).trans h.mem

theorem pack5 (e : Entry b d s) (h : Progress b d s t 5 18 0 (item s 0) s.regs.rsi) :
    ∃ u, Progress b d s u 6 21 1 (item s 0) s.regs.rsi := by
  have st := h.stable e (by decide)
  have f := fetch_step e 5 (by decide) h.pc h.live st (by
    change operands (⟨.mov .q (.mem {base := some .rsi}) (.reg .rax), 3⟩) t = _
    simp only [operands,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
      Ea.addr,Ea.offset,h.regs,Regs.get]
    simp only [show ∀ x : Val, x + 0 = x by intro x; exact BitVec.add_zero x]
    rfl)
  obtain ⟨regs,mem,pc,live,platform⟩ := putWord t h.live 0 3
  refine ⟨_, .snoc h.steps f, ?_, live, platform.trans h.platform, ?_, ?_⟩
  · refine pc.trans ?_
    rw [h.pc,BitVec.add_assoc]; rfl
  · refine regs.trans ?_
    rw [h.regs]
  · refine (congrArg byteView mem).trans ?_
    rw [byteView_write64,h.mem,h.regs]
    rfl

theorem pack6 (e : Entry b d s) (h : Progress b d s t 6 21 1 (item s 0) s.regs.rsi) :
    ∃ u, Progress b d s u 7 25 1 (item s 1) s.regs.rsi := by
  have st := h.stable e (by decide)
  have f := fetch_step e 6 (by decide) h.pc h.live st (by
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
    have eq : (byteView t.mem).read64 (s.regs.rdi + 24) = item s 1 :=
      st.value e.valid 24 (by decide)
    rw [byteView_read64]
    change ({s.regs with rsp := (buffers b d s).pack, rax := (byteView t.mem).read64 (s.regs.rdi + 24)} : Regs) = _
    rw [eq]
  · exact (congrArg byteView mem).trans h.mem

theorem pack7 (e : Entry b d s) (h : Progress b d s t 7 25 1 (item s 1) s.regs.rsi) :
    ∃ u, Progress b d s u 8 29 2 (item s 1) s.regs.rsi := by
  have st := h.stable e (by decide)
  have f := fetch_step e 7 (by decide) h.pc h.live st (by
    change operands (⟨.mov .q (.mem {base := some .rsi, disp := 8}) (.reg .rax), 4⟩) t = _
    simp only [operands,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
      Ea.addr,Ea.offset,h.regs,Regs.get]
    simp only [show ∀ x : Val, x + 0 = x by intro x; exact BitVec.add_zero x]
    rfl)
  obtain ⟨regs,mem,pc,live,platform⟩ := putWord t h.live 8 4
  refine ⟨_, .snoc h.steps f, ?_, live, platform.trans h.platform, ?_, ?_⟩
  · refine pc.trans ?_
    rw [h.pc,BitVec.add_assoc]; rfl
  · refine regs.trans ?_
    rw [h.regs]
  · refine (congrArg byteView mem).trans ?_
    rw [byteView_write64,h.mem,h.regs]
    rfl

theorem pack8 (e : Entry b d s) (h : Progress b d s t 8 29 2 (item s 1) s.regs.rsi) :
    ∃ u, Progress b d s u 9 33 2 (item s 2) s.regs.rsi := by
  have st := h.stable e (by decide)
  have f := fetch_step e 8 (by decide) h.pc h.live st (by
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
    have eq : (byteView t.mem).read64 (s.regs.rdi + 32) = item s 2 :=
      st.value e.valid 32 (by decide)
    rw [byteView_read64]
    change ({s.regs with rsp := (buffers b d s).pack, rax := (byteView t.mem).read64 (s.regs.rdi + 32)} : Regs) = _
    rw [eq]
  · exact (congrArg byteView mem).trans h.mem

theorem pack9 (e : Entry b d s) (h : Progress b d s t 9 33 2 (item s 2) s.regs.rsi) :
    ∃ u, Progress b d s u 10 37 3 (item s 2) s.regs.rsi := by
  have st := h.stable e (by decide)
  have f := fetch_step e 9 (by decide) h.pc h.live st (by
    change operands (⟨.mov .q (.mem {base := some .rsi, disp := 16}) (.reg .rax), 4⟩) t = _
    simp only [operands,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
      Ea.addr,Ea.offset,h.regs,Regs.get]
    simp only [show ∀ x : Val, x + 0 = x by intro x; exact BitVec.add_zero x]
    rfl)
  obtain ⟨regs,mem,pc,live,platform⟩ := putWord t h.live 16 4
  refine ⟨_, .snoc h.steps f, ?_, live, platform.trans h.platform, ?_, ?_⟩
  · refine pc.trans ?_
    rw [h.pc,BitVec.add_assoc]; rfl
  · refine regs.trans ?_
    rw [h.regs]
  · refine (congrArg byteView mem).trans ?_
    rw [byteView_write64,h.mem,h.regs]
    rfl

theorem pack10 (e : Entry b d s) (h : Progress b d s t 10 37 3 (item s 2) s.regs.rsi) :
    ∃ u, Progress b d s u 11 41 3 (item s 3) s.regs.rsi := by
  have st := h.stable e (by decide)
  have f := fetch_step e 10 (by decide) h.pc h.live st (by
    change operands (⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 40}), 4⟩) t = _
    simp only [operands,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
      Ea.addr,Ea.offset,h.regs,Regs.get]
    simp only [show ∀ x : Val, x + 0 = x by intro x; exact BitVec.add_zero x]
    rfl)
  obtain ⟨regs,mem,pc,live,platform⟩ := loadWord t h.live .rdi 40 4
  refine ⟨_, .snoc h.steps f, ?_, live, platform.trans h.platform, ?_, ?_⟩
  · refine pc.trans ?_
    rw [h.pc,BitVec.add_assoc]; rfl
  · refine regs.trans ?_
    rw [h.regs]
    have eq : (byteView t.mem).read64 (s.regs.rdi + 40) = item s 3 :=
      st.value e.valid 40 (by decide)
    rw [byteView_read64]
    change ({s.regs with rsp := (buffers b d s).pack, rax := (byteView t.mem).read64 (s.regs.rdi + 40)} : Regs) = _
    rw [eq]
  · exact (congrArg byteView mem).trans h.mem

theorem pack11 (e : Entry b d s) (h : Progress b d s t 11 41 3 (item s 3) s.regs.rsi) :
    ∃ u, Progress b d s u 12 45 4 (item s 3) s.regs.rsi := by
  have st := h.stable e (by decide)
  have f := fetch_step e 11 (by decide) h.pc h.live st (by
    change operands (⟨.mov .q (.mem {base := some .rsi, disp := 24}) (.reg .rax), 4⟩) t = _
    simp only [operands,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
      Ea.addr,Ea.offset,h.regs,Regs.get]
    simp only [show ∀ x : Val, x + 0 = x by intro x; exact BitVec.add_zero x]
    rfl)
  obtain ⟨regs,mem,pc,live,platform⟩ := putWord t h.live 24 4
  refine ⟨_, .snoc h.steps f, ?_, live, platform.trans h.platform, ?_, ?_⟩
  · refine pc.trans ?_
    rw [h.pc,BitVec.add_assoc]; rfl
  · refine regs.trans ?_
    rw [h.regs]
  · refine (congrArg byteView mem).trans ?_
    rw [byteView_write64,h.mem,h.regs]
    rfl

theorem pack12 (e : Entry b d s) (h : Progress b d s t 12 45 4 (item s 3) s.regs.rsi) :
    ∃ u, Progress b d s u 13 49 4 (item s 4) s.regs.rsi := by
  have st := h.stable e (by decide)
  have f := fetch_step e 12 (by decide) h.pc h.live st (by
    change operands (⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 48}), 4⟩) t = _
    simp only [operands,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
      Ea.addr,Ea.offset,h.regs,Regs.get]
    simp only [show ∀ x : Val, x + 0 = x by intro x; exact BitVec.add_zero x]
    rfl)
  obtain ⟨regs,mem,pc,live,platform⟩ := loadWord t h.live .rdi 48 4
  refine ⟨_, .snoc h.steps f, ?_, live, platform.trans h.platform, ?_, ?_⟩
  · refine pc.trans ?_
    rw [h.pc,BitVec.add_assoc]; rfl
  · refine regs.trans ?_
    rw [h.regs]
    have eq : (byteView t.mem).read64 (s.regs.rdi + 48) = item s 4 :=
      st.value e.valid 48 (by decide)
    rw [byteView_read64]
    change ({s.regs with rsp := (buffers b d s).pack, rax := (byteView t.mem).read64 (s.regs.rdi + 48)} : Regs) = _
    rw [eq]
  · exact (congrArg byteView mem).trans h.mem

theorem pack13 (e : Entry b d s) (h : Progress b d s t 13 49 4 (item s 4) s.regs.rsi) :
    ∃ u, Progress b d s u 14 53 5 (item s 4) s.regs.rsi := by
  have st := h.stable e (by decide)
  have f := fetch_step e 13 (by decide) h.pc h.live st (by
    change operands (⟨.mov .q (.mem {base := some .rsi, disp := 32}) (.reg .rax), 4⟩) t = _
    simp only [operands,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
      Ea.addr,Ea.offset,h.regs,Regs.get]
    simp only [show ∀ x : Val, x + 0 = x by intro x; exact BitVec.add_zero x]
    rfl)
  obtain ⟨regs,mem,pc,live,platform⟩ := putWord t h.live 32 4
  refine ⟨_, .snoc h.steps f, ?_, live, platform.trans h.platform, ?_, ?_⟩
  · refine pc.trans ?_
    rw [h.pc,BitVec.add_assoc]; rfl
  · refine regs.trans ?_
    rw [h.regs]
  · refine (congrArg byteView mem).trans ?_
    rw [byteView_write64,h.mem,h.regs]
    rfl

theorem pack14 (e : Entry b d s) (h : Progress b d s t 14 53 5 (item s 4) s.regs.rsi) :
    ∃ u, Progress b d s u 15 57 5 (item s 5) s.regs.rsi := by
  have st := h.stable e (by decide)
  have f := fetch_step e 14 (by decide) h.pc h.live st (by
    change operands (⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 56}), 4⟩) t = _
    simp only [operands,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
      Ea.addr,Ea.offset,h.regs,Regs.get]
    simp only [show ∀ x : Val, x + 0 = x by intro x; exact BitVec.add_zero x]
    rfl)
  obtain ⟨regs,mem,pc,live,platform⟩ := loadWord t h.live .rdi 56 4
  refine ⟨_, .snoc h.steps f, ?_, live, platform.trans h.platform, ?_, ?_⟩
  · refine pc.trans ?_
    rw [h.pc,BitVec.add_assoc]; rfl
  · refine regs.trans ?_
    rw [h.regs]
    have eq : (byteView t.mem).read64 (s.regs.rdi + 56) = item s 5 :=
      st.value e.valid 56 (by decide)
    rw [byteView_read64]
    change ({s.regs with rsp := (buffers b d s).pack, rax := (byteView t.mem).read64 (s.regs.rdi + 56)} : Regs) = _
    rw [eq]
  · exact (congrArg byteView mem).trans h.mem

theorem pack15 (e : Entry b d s) (h : Progress b d s t 15 57 5 (item s 5) s.regs.rsi) :
    ∃ u, Progress b d s u 16 61 6 (item s 5) s.regs.rsi := by
  have st := h.stable e (by decide)
  have f := fetch_step e 15 (by decide) h.pc h.live st (by
    change operands (⟨.mov .q (.mem {base := some .rsi, disp := 40}) (.reg .rax), 4⟩) t = _
    simp only [operands,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
      Ea.addr,Ea.offset,h.regs,Regs.get]
    simp only [show ∀ x : Val, x + 0 = x by intro x; exact BitVec.add_zero x]
    rfl)
  obtain ⟨regs,mem,pc,live,platform⟩ := putWord t h.live 40 4
  refine ⟨_, .snoc h.steps f, ?_, live, platform.trans h.platform, ?_, ?_⟩
  · refine pc.trans ?_
    rw [h.pc,BitVec.add_assoc]; rfl
  · refine regs.trans ?_
    rw [h.regs]
  · refine (congrArg byteView mem).trans ?_
    rw [byteView_write64,h.mem,h.regs]
    rfl

theorem pack16 (e : Entry b d s) (h : Progress b d s t 16 61 6 (item s 5) s.regs.rsi) :
    ∃ u, Progress b d s u 17 65 6 (item s 6) s.regs.rsi := by
  have st := h.stable e (by decide)
  have f := fetch_step e 16 (by decide) h.pc h.live st (by
    change operands (⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 64}), 4⟩) t = _
    simp only [operands,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
      Ea.addr,Ea.offset,h.regs,Regs.get]
    simp only [show ∀ x : Val, x + 0 = x by intro x; exact BitVec.add_zero x]
    rfl)
  obtain ⟨regs,mem,pc,live,platform⟩ := loadWord t h.live .rdi 64 4
  refine ⟨_, .snoc h.steps f, ?_, live, platform.trans h.platform, ?_, ?_⟩
  · refine pc.trans ?_
    rw [h.pc,BitVec.add_assoc]; rfl
  · refine regs.trans ?_
    rw [h.regs]
    have eq : (byteView t.mem).read64 (s.regs.rdi + 64) = item s 6 :=
      st.value e.valid 64 (by decide)
    rw [byteView_read64]
    change ({s.regs with rsp := (buffers b d s).pack, rax := (byteView t.mem).read64 (s.regs.rdi + 64)} : Regs) = _
    rw [eq]
  · exact (congrArg byteView mem).trans h.mem

theorem pack17 (e : Entry b d s) (h : Progress b d s t 17 65 6 (item s 6) s.regs.rsi) :
    ∃ u, Progress b d s u 18 69 7 (item s 6) s.regs.rsi := by
  have st := h.stable e (by decide)
  have f := fetch_step e 17 (by decide) h.pc h.live st (by
    change operands (⟨.mov .q (.mem {base := some .rsi, disp := 48}) (.reg .rax), 4⟩) t = _
    simp only [operands,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
      Ea.addr,Ea.offset,h.regs,Regs.get]
    simp only [show ∀ x : Val, x + 0 = x by intro x; exact BitVec.add_zero x]
    rfl)
  obtain ⟨regs,mem,pc,live,platform⟩ := putWord t h.live 48 4
  refine ⟨_, .snoc h.steps f, ?_, live, platform.trans h.platform, ?_, ?_⟩
  · refine pc.trans ?_
    rw [h.pc,BitVec.add_assoc]; rfl
  · refine regs.trans ?_
    rw [h.regs]
  · refine (congrArg byteView mem).trans ?_
    rw [byteView_write64,h.mem,h.regs]
    rfl

theorem pack18 (e : Entry b d s) (h : Progress b d s t 18 69 7 (item s 6) s.regs.rsi) :
    ∃ u, Progress b d s u 19 71 7 0 s.regs.rsi := by
  have st := h.stable e (by decide)
  have f := fetch_step e 18 (by decide) h.pc h.live st (by
    rfl)
  obtain ⟨regs,mem,pc,live,platform⟩ := effect18 t h.live
  refine ⟨_, .snoc h.steps f, ?_, live, platform.trans h.platform, ?_, ?_⟩
  · refine pc.trans ?_
    rw [h.pc,BitVec.add_assoc]; rfl
  · refine regs.trans ?_
    rw [h.regs]
  · exact (congrArg byteView mem).trans h.mem

theorem pack20 (e : Entry b d s) (h : Long b d s t 20 73 0 (count s) s.regs.rsi) :
    ∃ u, Long b d s u 21 83 0 tag s.regs.rsi := by
  have st := h.stable e (by decide)
  have f := fetch_step e 20 (by decide) h.pc h.live st (by
    rfl)
  obtain ⟨start,first,rest⟩ := h.steps
  obtain ⟨regs,mem,pc,live,platform⟩ := effect20 t h.live
  refine ⟨_, ⟨start,first,.snoc rest f⟩, ?_, live, platform.trans h.platform, ?_, ?_⟩
  · refine pc.trans ?_
    rw [h.pc,BitVec.add_assoc]; rfl
  · refine regs.trans ?_
    rw [h.regs]
  · exact (congrArg byteView mem).trans h.mem

theorem pack21 (e : Entry b d s) (h : Long b d s t 21 83 0 tag s.regs.rsi) :
    ∃ u, Long b d s u 22 86 1 tag s.regs.rsi := by
  have st := h.stable e (by decide)
  have f := fetch_step e 21 (by decide) h.pc h.live st (by
    change operands (⟨.mov .q (.mem {base := some .rsi}) (.reg .rax), 3⟩) t = _
    simp only [operands,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
      Ea.addr,Ea.offset,h.regs,Regs.get]
    simp only [show ∀ x : Val, x + 0 = x by intro x; exact BitVec.add_zero x]
    rfl)
  obtain ⟨start,first,rest⟩ := h.steps
  obtain ⟨regs,mem,pc,live,platform⟩ := putWord t h.live 0 3
  refine ⟨_, ⟨start,first,.snoc rest f⟩, ?_, live, platform.trans h.platform, ?_, ?_⟩
  · refine pc.trans ?_
    rw [h.pc,BitVec.add_assoc]; rfl
  · refine regs.trans ?_
    rw [h.regs]
  · refine (congrArg byteView mem).trans ?_
    rw [byteView_write64,h.mem,h.regs]
    rfl

theorem pack22 (e : Entry b d s) (h : Long b d s t 22 86 1 tag s.regs.rsi) :
    ∃ u, Long b d s u 23 90 1 tag (s.regs.rsi + 8) := by
  have st := h.stable e (by decide)
  have f := fetch_step e 22 (by decide) h.pc h.live st (by
    rfl)
  obtain ⟨start,first,rest⟩ := h.steps
  obtain ⟨regs,mem,pc,live,platform⟩ := effect22 t h.live
  refine ⟨_, ⟨start,first,.snoc rest f⟩, ?_, live, platform.trans h.platform, ?_, ?_⟩
  · refine pc.trans ?_
    rw [h.pc,BitVec.add_assoc]; rfl
  · refine regs.trans ?_
    rw [h.regs]
  · exact (congrArg byteView mem).trans h.mem


end Libp2p.PeerIdProto.X86_64
