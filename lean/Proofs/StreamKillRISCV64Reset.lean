import Proofs.StreamKillRISCV64Called
noncomputable section
namespace Libp2p.StreamKill.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg28 put28 reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 2100000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

theorem stepReset (e : Boundary c p s) (d : Args c p s t)
    (b13 : ¬(c.q.kind ≠ 3))
    (b15 : ¬(flags c.q &&& 128 = 0))
    (finished : flags c.q &&& 80 ≠ 80)
    (b17 : ¬(room c.q < 24)) :
    ∃ u, Segment c.base c.caller t (suffixPath c) u ∧ Called c p s u := by
  let m14 := t
  have l14 := d.live
  rw [if_neg b13] at l14
  have enough := b17
  have src14 : m14.regs.get? .x14 = some (flags c.q) := by
    simp (disch := decide) only [m14,advance_other,advance_known,store_other,proceeded,redirected,d.x2,d.x10,d.x11,d.x12,d.x13,d.x14,d.x15,d.x16,d.x17,d.x5,d.x6]
  have ex14 := ShellSize.RISCV64.execute_andi (prepared c.base 14 m14) _ (.Regidx 14) (.Regidx 7) 128 _
    (reg14 _ _ ((prepare_read (by decide)).trans src14)) (put7 _ _)
  let m15 := advanceRegister c.base 14 m14 .x7 (flags c.q &&& 128)
  obtain ⟨h14,l15⟩ := l14.writeReg (j:=15) e .x7 (flags c.q &&& 128) rfl (by decide) rfl ex14
  have r14 : Recorded c (event c.base 14) m14 m15 := h14.recorded rfl
  have left15 : m15.regs.get? .x7 = some (flags c.q &&& 128) := by
    simp (disch := decide) only [m15,m14,advance_other,advance_known,store_other,proceeded,redirected,d.x2,d.x10,d.x11,d.x12,d.x13,d.x14,d.x15,d.x16,d.x17,d.x5,d.x6]
  let m16 := proceed c.base 15 m15
  have ex15 := branch15 e l15 left15
  dsimp only at ex15
  erw [if_neg b15] at ex15
  obtain ⟨h15,l16⟩ := l15.fall (j:=16) e rfl ex15
  have r15 : Recorded c (event c.base 15) m15 m16 := h15.recorded rfl
  have srcFlags : m16.regs.get? .x14 = some (flags c.q) := by
    simp (disch := decide) only [m16,m15,m14,proceeded,advance_other,d.x14]
  have andStep := ShellSize.RISCV64.execute_andi (prepared c.base 16 m16) _ (.Regidx 14) (.Regidx 7) 80 _
    (reg14 _ _ ((prepare_read (by decide)).trans srcFlags)) (put7 _ _)
  let masked := advanceRegister c.base 16 m16 .x7 (flags c.q &&& 80)
  obtain ⟨maskEdge,lMask⟩ := l16.writeReg (j:=17) e .x7 (flags c.q &&& 80) rfl (by decide) rfl andStep
  have recMask : Recorded c (event c.base 16) m16 masked := maskEdge.recorded rfl
  have setStep := Observed.RISCV64.execute_addi (prepared c.base 17 masked) _ (.Regidx 0) (.Regidx 28) 80 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 17 masked) = .ok 0#64 _ from rfl) (put28 _ _)
  let loaded := advanceRegister c.base 17 masked .x28 (80#64)
  obtain ⟨setEdge,lSet⟩ := lMask.writeReg (j:=18) e .x28 (80#64) rfl (by decide) rfl setStep
  have recSet : Recorded c (event c.base 17) masked loaded := setEdge.recorded rfl
  have checkL : loaded.regs.get? .x7 = some (flags c.q &&& 80) := by
    simp (disch := decide) only [loaded,masked,advance_other,advance_known]
  have checkR : loaded.regs.get? .x28 = some (80#64) := by
    simp (disch := decide) only [loaded,advance_known]
  have test := branch18 e lSet checkL checkR
  dsimp only at test
  erw [if_neg finished] at test
  let ready := proceed c.base 18 loaded
  obtain ⟨skipEdge,lReady⟩ := lSet.fall (j:=19) e rfl test
  have recEnd : Recorded c (event c.base 18) loaded ready := skipEdge.recorded rfl
  have ex16 := Observed.RISCV64.execute_addi (prepared c.base 19 ready) _ (.Regidx 0) (.Regidx 6) 24 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 19 ready) = .ok 0#64 _ from rfl) (put6 _ _)
  let m17 := advanceRegister c.base 19 ready .x6 (24#64)
  obtain ⟨h16,l17⟩ := lReady.writeReg (j:=20) e .x6 (24#64) rfl (by decide) rfl ex16
  have r16 : Recorded c (event c.base 19) ready m17 := h16.recorded rfl
  have left17 : m17.regs.get? .x16 = some (room c.q) := by
    simp (disch := decide) only [m17,ready,loaded,masked,m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,d.x2,d.x10,d.x11,d.x12,d.x13,d.x14,d.x15,d.x16,d.x17,d.x5,d.x6]
  have right17 : m17.regs.get? .x6 = some (24#64) := by
    simp (disch := decide) only [m17,ready,loaded,masked,m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,d.x2,d.x10,d.x11,d.x12,d.x13,d.x14,d.x15,d.x16,d.x17,d.x5,d.x6]
  let m18 := proceed c.base 20 m17
  have ex17 := branch20 e l17 left17 right17
  dsimp only at ex17
  erw [if_neg b17] at ex17
  obtain ⟨h17,l18⟩ := l17.fall (j:=21) e rfl ex17
  have r17 : Recorded c (event c.base 20) m17 m18 := h17.recorded rfl
  have ptr18 : m18.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m18,m17,ready,loaded,masked,m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,d.x2,d.x10,d.x11,d.x12,d.x13,d.x14,d.x15,d.x16,d.x17,d.x5,d.x6]
  have ok18 : c.readable (c.request+160) 8 := ⟨rfl,.inr (.inr (.inl rfl))⟩
  have read18 : loadWord p m18 (c.request+160) = c.q.handle := by
    have eq18 : m18.mem = (spills c p s).mem := d.mem
    rw [sameRead p eq18,readField e (.inr (.inl rfl) : c.field (c.request+160))]
    exact e.inputs.2.1
  let m19 := advanceRegister c.base 21 m18 .x7 (c.q.handle)
  obtain ⟨h18,l19⟩ := l18.load (j:=22) (ptr:=c.request) (a:=c.request+160) (word:=c.q.handle) e
    (.Regidx 11) (.Regidx 7) 160 .x7 id rfl ok18 (alignRead e ok18) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr18))
    read18 put7 rfl (by decide) rfl
  have r18 : Recorded c (event c.base 21 (some (c.request+160,8))) m18 m19 := by
    apply h18.recorded
    change event c.base 21 ((m18.regs.get? .x11).map (fun y => (y + (160#64),8))) = _
    rw [ptr18]; rfl
  have ex19 := Observed.RISCV64.execute_addi (prepared c.base 22 m19) _ (.Regidx 0) (.Regidx 28) 15 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 22 m19) = .ok 0#64 _ from rfl) (put28 _ _)
  let m20 := advanceRegister c.base 22 m19 .x28 (15#64)
  obtain ⟨h19,l20⟩ := l19.writeReg (j:=23) e .x28 (15#64) rfl (by decide) rfl ex19
  have r19 : Recorded c (event c.base 22) m19 m20 := h19.recorded rfl
  let m32 := redirect c.base 23 35 m20
  obtain ⟨h20,l32⟩ := l20.taken (j:=35) e (branch23 e l20)
  have r20 : Recorded c (event c.base 23) m20 m32 := h20.recorded rfl
  have lhs32 : m32.regs.get? .x5 = some (count c.q) := by
    simp (disch := decide) only [m32,m20,m19,m18,m17,ready,loaded,masked,m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,d.x2,d.x10,d.x11,d.x12,d.x13,d.x14,d.x15,d.x16,d.x17,d.x5,d.x6]
  have rhs32 : m32.regs.get? .x6 = some (24#64) := by
    simp (disch := decide) only [m32,m20,m19,m18,m17,ready,loaded,masked,m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,d.x2,d.x10,d.x11,d.x12,d.x13,d.x14,d.x15,d.x16,d.x17,d.x5,d.x6]
  have ex32 := Observed.RISCV64.execute_add (prepared c.base 35 m32) _ (.Regidx 6) (.Regidx 5) (.Regidx 5) _ _
    (reg5 _ _ ((prepare_read (by decide)).trans lhs32)) (reg6 _ _ ((prepare_read (by decide)).trans rhs32)) (put5 _ _)
  let m33 := advanceRegister c.base 35 m32 .x5 (count c.q + 24#64)
  obtain ⟨h32,l33⟩ := l32.writeReg (j:=36) e .x5 (count c.q + 24#64) rfl (by decide) rfl ex32
  have r32 : Recorded c (event c.base 35) m32 m33 := h32.recorded rfl
  have ok33 : c.writable (c.actions+16) := .inr (.inl ⟨enough,.inl rfl⟩)
  have ptr33 : m33.regs.get? .x12 = some c.actions := by
    simp (disch := decide) only [m33,m32,m20,m19,m18,m17,ready,loaded,masked,m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,d.x2,d.x10,d.x11,d.x12,d.x13,d.x14,d.x15,d.x16,d.x17,d.x5,d.x6]
  have val33 : m33.regs.get? .x5 = some (count c.q + 24#64) := by
    simp (disch := decide) only [m33,m32,m20,m19,m18,m17,ready,loaded,masked,m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,d.x2,d.x10,d.x11,d.x12,d.x13,d.x14,d.x15,d.x16,d.x17,d.x5,d.x6]
  let m34 := storeAdvanced p c.base 36 m33 (c.actions+16) (count c.q + 24#64)
  obtain ⟨h33,l34⟩ := l33.store (j:=37) (word:=count c.q + 24#64) (ptr:=c.actions) (a:=c.actions+16) e
    (.Regidx 5) (.Regidx 12) 16 rfl ok33 (alignWrite e ok33) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans ptr33))
    (reg5 _ _ ((prepare_read (by decide)).trans val33)) rfl
  have r33 : Recorded c (event c.base 36 (some (c.actions+16,8))) m33 m34 := by
    apply h33.recorded
    change event c.base 36 ((m33.regs.get? .x12).map (fun y => (y + (16#64),8))) = _
    rw [ptr33]; rfl
  have eq34 := storeEq (d.mem) (c.actions+16) (count c.q + 24#64) p
  have ch34 := actionWrite e (a:=c.actions+16) (.inl ⟨enough,.inl rfl⟩) ((Delta.refl p c.edits (spills c p s)).same d.mem) (count c.q + 24#64)
  have ok34 : c.writable (c.dest) := .inr (.inl ⟨enough,.inr (.inl rfl)⟩)
  have ptr34 : m34.regs.get? .x17 = some c.dest := by
    simp (disch := decide) only [m34,m33,m32,m20,m19,m18,m17,ready,loaded,masked,m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,d.x2,d.x10,d.x11,d.x12,d.x13,d.x14,d.x15,d.x16,d.x17,d.x5,d.x6]
  have val34 : m34.regs.get? .x6 = some (24#64) := by
    simp (disch := decide) only [m34,m33,m32,m20,m19,m18,m17,ready,loaded,masked,m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,d.x2,d.x10,d.x11,d.x12,d.x13,d.x14,d.x15,d.x16,d.x17,d.x5,d.x6]
  let m35 := storeAdvanced p c.base 37 m34 (c.dest) (24#64)
  obtain ⟨h34,l35⟩ := l34.store (j:=38) (word:=24#64) (ptr:=c.dest) (a:=c.dest) e
    (.Regidx 6) (.Regidx 17) 0 rfl ok34 (alignWrite e ok34) (BitVec.add_zero _)
    (reg17 _ _ ((prepare_read (by decide)).trans ptr34))
    (reg6 _ _ ((prepare_read (by decide)).trans val34)) rfl
  have r34 : Recorded c (event c.base 37 (some (c.dest,8))) m34 m35 := by
    apply h34.recorded
    change event c.base 37 ((m34.regs.get? .x17).map (fun y => (y + (0#64),8))) = _
    rw [ptr34]; simp
  have eq35 := storeEq (eq34) (c.dest) (24#64) p
  have ch35 := actionWrite e (a:=c.dest) (.inl ⟨enough,.inr (.inl rfl)⟩) (ch34) (24#64)
  have ok35 : c.writable (c.dest+8) := .inr (.inl ⟨enough,.inr (.inr (.inl rfl))⟩)
  have ptr35 : m35.regs.get? .x17 = some c.dest := by
    simp (disch := decide) only [m35,m34,m33,m32,m20,m19,m18,m17,ready,loaded,masked,m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,d.x2,d.x10,d.x11,d.x12,d.x13,d.x14,d.x15,d.x16,d.x17,d.x5,d.x6]
  have val35 : m35.regs.get? .x28 = some (15#64) := by
    simp (disch := decide) only [m35,m34,m33,m32,m20,m19,m18,m17,ready,loaded,masked,m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,d.x2,d.x10,d.x11,d.x12,d.x13,d.x14,d.x15,d.x16,d.x17,d.x5,d.x6]
  let m36 := storeAdvanced p c.base 38 m35 (c.dest+8) (15#64)
  obtain ⟨h35,l36⟩ := l35.store (j:=39) (word:=15#64) (ptr:=c.dest) (a:=c.dest+8) e
    (.Regidx 28) (.Regidx 17) 8 rfl ok35 (alignWrite e ok35) rfl
    (reg17 _ _ ((prepare_read (by decide)).trans ptr35))
    (reg28 _ _ ((prepare_read (by decide)).trans val35)) rfl
  have r35 : Recorded c (event c.base 38 (some (c.dest+8,8))) m35 m36 := by
    apply h35.recorded
    change event c.base 38 ((m35.regs.get? .x17).map (fun y => (y + (8#64),8))) = _
    rw [ptr35]; rfl
  have eq36 := storeEq (eq35) (c.dest+8) (15#64) p
  have ch36 := actionWrite e (a:=c.dest+8) (.inl ⟨enough,.inr (.inr (.inl rfl))⟩) (ch35) (15#64)
  have ok36 : c.writable (c.dest+16) := .inr (.inl ⟨enough,.inr (.inr (.inr (rfl)))⟩)
  have ptr36 : m36.regs.get? .x17 = some c.dest := by
    simp (disch := decide) only [m36,m35,m34,m33,m32,m20,m19,m18,m17,ready,loaded,masked,m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,d.x2,d.x10,d.x11,d.x12,d.x13,d.x14,d.x15,d.x16,d.x17,d.x5,d.x6]
  have val36 : m36.regs.get? .x7 = some (c.q.handle) := by
    simp (disch := decide) only [m36,m35,m34,m33,m32,m20,m19,m18,m17,ready,loaded,masked,m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,d.x2,d.x10,d.x11,d.x12,d.x13,d.x14,d.x15,d.x16,d.x17,d.x5,d.x6]
  let m37 := storeAdvanced p c.base 39 m36 (c.dest+16) (c.q.handle)
  obtain ⟨h36,l37⟩ := l36.store (j:=40) (word:=c.q.handle) (ptr:=c.dest) (a:=c.dest+16) e
    (.Regidx 7) (.Regidx 17) 16 rfl ok36 (alignWrite e ok36) rfl
    (reg17 _ _ ((prepare_read (by decide)).trans ptr36))
    (reg7 _ _ ((prepare_read (by decide)).trans val36)) rfl
  have r36 : Recorded c (event c.base 39 (some (c.dest+16,8))) m36 m37 := by
    apply h36.recorded
    change event c.base 39 ((m36.regs.get? .x17).map (fun y => (y + (16#64),8))) = _
    rw [ptr36]; rfl
  have eq37 := storeEq (eq36) (c.dest+16) (c.q.handle) p
  have ch37 := actionWrite e (a:=c.dest+16) (.inl ⟨enough,.inr (.inr (.inr (rfl)))⟩) (ch36) (c.q.handle)
  have path : suffixPath c = pathReset c := by
    unfold suffixPath
    grind
  have how : delivery c.q = .reset := by
    unfold delivery notice
    grind
  have eq : m37.mem = (pending c p s).mem := by
    rw [pending,emit,how]
    exact eq37
  have changes : Delta p c.edits (spills c p s) m37 := ch37
  have sp : m37.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m37,m36,m35,m34,m33,m32,m20,m19,m18,m17,ready,loaded,masked,m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,d.x2,d.x10,d.x11,d.x12,d.x13,d.x14,d.x15,d.x16,d.x17,d.x5,d.x6]
  have x : m37.regs.get? .x10 = some c.state := by
    simp (disch := decide) only [m37,m36,m35,m34,m33,m32,m20,m19,m18,m17,ready,loaded,masked,m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,d.x2,d.x10,d.x11,d.x12,d.x13,d.x14,d.x15,d.x16,d.x17,d.x5,d.x6]
  have y : m37.regs.get? .x11 = some c.request := by
    simp (disch := decide) only [m37,m36,m35,m34,m33,m32,m20,m19,m18,m17,ready,loaded,masked,m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,d.x2,d.x10,d.x11,d.x12,d.x13,d.x14,d.x15,d.x16,d.x17,d.x5,d.x6]
  obtain ⟨r37,done⟩ := dispatch e l37 sp x y eq changes
  rw [path]
  exact ⟨_,r14 (r15 (recMask (recSet (recEnd (r16 (r17 (r18 (r19 (r20 (r32 (r33 (r34 (r35 (r36 (r37 (.done _)))))))))))))))),done⟩

end Libp2p.StreamKill.RISCV64
