import Proofs.GSRpcRISCV64Shifts
import Proofs.YamuxEmitRISCV64Words
import Proofs.YamuxEmitRISCV64Branch
noncomputable section
namespace Libp2p.YamuxEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 8500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


open SeenFind (AtByte)
open IdxFind.RISCV64 (reg28 put28)
variable {m n : Machine} {rs : List Record} {z : Spot}

private theorem execute_srli (s after : Machine) (src dst : regidx) (value : BitVec 64)
    (read : (rX_bits src).run s = .ok value s)
    (write : (wX_bits dst ((value >>> (1 : Nat)))).run s = .ok () after) :
    (execute_SHIFTIOP 1 src dst .SRLI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  have bits : Sail.shift_bits_right value
      (Sail.BitVec.extractLsb (1 : BitVec 6) (Int.ofNat Functions.log2_xlen - 1).toNat 0) = (value >>> (1 : Nat)) := by rfl
  erw [bits]
  erw [write]
  rfl


private theorem choose (f : Word) (ok : bit f 6) :
    (if f &&& 4 = 0 then (f &&& 2) >>> (1 : Nat) else 2) = (if bit f 4 then 2 else 1) := by
  unfold bit at *
  by_cases h : f &&& 4 = 0
  · rw [if_pos h,if_neg (fun ne => ne h)]
    have low (x : Word) (m : 7 &&& x = x) : f &&& x = (f &&& 7) &&& x := by
      rw [BitVec.and_assoc,m]
    rw [low 6 (by decide)] at ok
    rw [low 4 (by decide)] at h
    rw [low 2 (by decide)]
    have bound : (f &&& 7).toNat < 8 := by
      rw [BitVec.toNat_and]
      change f.toNat &&& (2^3-1) < 8
      rw [Nat.and_two_pow_sub_one_eq_mod]
      omega
    generalize f &&& 7 = a at *
    revert h ok
    have casesLow : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by
      simp only [← BitVec.toNat_inj]
      change a.toNat = 0 ∨ a.toNat = 1 ∨ a.toNat = 2 ∨ a.toNat = 3 ∨ a.toNat = 4 ∨ a.toNat = 5 ∨ a.toNat = 6 ∨ a.toNat = 7
      omega
    rcases casesLow with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · rw [if_neg h,if_pos h]

theorem step_openCallYes (e : Boundary c p s) (g : Cursor) (choice : (bit g.flags 4)) :
    Progress c p s ⟨.openCall,g⟩ := by
  intro rs path ok t inv
  obtain ⟨f,agree,pc,sp,cur,ans⟩ := inv
  obtain ⟨k9,k18,k19,k20,k21,k22,k24,k25,k26,ext⟩ := cur
  have l77 : Live c p s t 77 := f.live e pc
  let m77 := t
  have cond : bit g.flags 6 ∧ ¬g.room c.q < 12 := ok
  have valid : Ready c.q g := e.valid _ _ path
  have gap : c.actions+c.q.skip+c.q.capacity - c.buffers.pos c.q g = g.room c.q := by
    simp only [Call.buffers,Addresses.pos,Cursor.pos,Cursor.room]; bv_omega
  have src77 : m77.regs.get? .x21 = some (g.flags) := by
    simp (disch := decide) only [m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex77 := ShellSize.RISCV64.execute_andi (prepared c.base 77 m77) _ (.Regidx 21) (.Regidx 5) 6 _
    (reg21 _ _ ((prepare_read (by decide)).trans src77)) (put5 _ _)
  let m78 := advanceRegister c.base 77 m77 .x5 (g.flags &&& 6#64)
  obtain ⟨h77,l78⟩ := l77.writeReg (j:=78) e .x5 (g.flags &&& 6#64) rfl (by decide) rfl ex77
  have r77 : Recorded c (event c.base 77) m77 m78 := h77.recorded rfl
  have lhs78 : m78.regs.get? .x5 = some ((g.flags &&& 6#64)) := by
    simp (disch := decide) only [m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have br78 := branch78 e l78 lhs78
  dsimp only at br78
  have test78 : ¬((g.flags &&& 6#64) = 0#64) := by simpa [bit] using cond.1
  erw [if_neg test78] at br78
  let m79 := proceed c.base 78 m78
  obtain ⟨h78,l79⟩ := l78.fall (j:=79) e rfl br78
  have r78 : Recorded c (event c.base 78) m78 m79 := h78.recorded rfl
  have lhs79 : m79.regs.get? .x20 = some ((c.actions+c.q.skip+c.q.capacity)) := by
    simp (disch := decide) only [m79,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have rhs79 : m79.regs.get? .x19 = some ((c.buffers.pos c.q g)) := by
    simp (disch := decide) only [m79,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex79 := Observed.RISCV64.execute_sub (prepared c.base 79 m79) _ (.Regidx 19) (.Regidx 20) (.Regidx 5) _ _
    (reg20 _ _ ((prepare_read (by decide)).trans lhs79)) (reg19 _ _ ((prepare_read (by decide)).trans rhs79)) (put5 _ _)
  let m80 := advanceRegister c.base 79 m79 .x5 ((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g))
  obtain ⟨h79,l80⟩ := l79.writeReg (j:=80) e .x5 ((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g)) rfl (by decide) rfl ex79
  have r79 : Recorded c (event c.base 79) m79 m80 := h79.recorded rfl
  have ex80 := Observed.RISCV64.execute_addi (prepared c.base 80 m80) _ (.Regidx 0) (.Regidx 6) 12 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 80 m80) = .ok 0#64 _ from rfl) (put6 _ _)
  let m81 := advanceRegister c.base 80 m80 .x6 (12#64)
  obtain ⟨h80,l81⟩ := l80.writeReg (j:=81) e .x6 (12#64) rfl (by decide) rfl ex80
  have r80 : Recorded c (event c.base 80) m80 m81 := h80.recorded rfl
  have lhs81 : m81.regs.get? .x5 = some (((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g))) := by
    simp (disch := decide) only [m81,m80,m79,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have rhs81 : m81.regs.get? .x6 = some ((12#64)) := by
    simp (disch := decide) only [m81,m80,m79,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have br81 := branch81 e l81 lhs81 rhs81
  dsimp only at br81
  have test81 : ¬((((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g))).toNat < ((12#64)).toNat) := by rw [gap]; exact cond.2
  erw [if_neg test81] at br81
  let m82 := proceed c.base 81 m81
  obtain ⟨h81,l82⟩ := l81.fall (j:=82) e rfl br81
  have r81 : Recorded c (event c.base 81) m81 m82 := h81.recorded rfl
  have src82 : m82.regs.get? .x21 = some (g.flags) := by
    simp (disch := decide) only [m82,m81,m80,m79,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex82 := ShellSize.RISCV64.execute_andi (prepared c.base 82 m82) _ (.Regidx 21) (.Regidx 12) 2 _
    (reg21 _ _ ((prepare_read (by decide)).trans src82)) (put12 _ _)
  let m83 := advanceRegister c.base 82 m82 .x12 (g.flags &&& 2#64)
  obtain ⟨h82,l83⟩ := l82.writeReg (j:=83) e .x12 (g.flags &&& 2#64) rfl (by decide) rfl ex82
  have r82 : Recorded c (event c.base 82) m82 m83 := h82.recorded rfl
  have src83 : m83.regs.get? .x12 = some ((g.flags &&& 2#64)) := by
    simp (disch := decide) only [m83,m82,m81,m80,m79,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex83 := execute_srli (prepared c.base 83 m83) _ (.Regidx 12) (.Regidx 12) _ (reg12 _ _ ((prepare_read (by decide)).trans src83)) (put12 _ _)
  let m84 := advanceRegister c.base 83 m83 .x12 ((g.flags &&& 2#64) >>> (1 : Nat))
  obtain ⟨h83,l84⟩ := l83.writeReg (j:=84) e .x12 ((g.flags &&& 2#64) >>> (1 : Nat)) rfl (by decide) rfl ex83
  have r83 : Recorded c (event c.base 83) m83 m84 := h83.recorded rfl
  have src84 : m84.regs.get? .x21 = some (g.flags) := by
    simp (disch := decide) only [m84,m83,m82,m81,m80,m79,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex84 := ShellSize.RISCV64.execute_andi (prepared c.base 84 m84) _ (.Regidx 21) (.Regidx 5) 4 _
    (reg21 _ _ ((prepare_read (by decide)).trans src84)) (put5 _ _)
  let m85 := advanceRegister c.base 84 m84 .x5 (g.flags &&& 4#64)
  obtain ⟨h84,l85⟩ := l84.writeReg (j:=85) e .x5 (g.flags &&& 4#64) rfl (by decide) rfl ex84
  have r84 : Recorded c (event c.base 84) m84 m85 := h84.recorded rfl
  have lhs85 : m85.regs.get? .x5 = some ((g.flags &&& 4#64)) := by
    simp (disch := decide) only [m85,m84,m83,m82,m81,m80,m79,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have br85 := branch85 e l85 lhs85
  dsimp only at br85
  have test85 : ¬((g.flags &&& 4#64) = 0#64) := by simpa [bit] using choice
  erw [if_neg test85] at br85
  let m86 := proceed c.base 85 m85
  obtain ⟨h85,l86⟩ := l85.fall (j:=86) e rfl br85
  have r85 : Recorded c (event c.base 85) m85 m86 := h85.recorded rfl
  have ex86 := Observed.RISCV64.execute_addi (prepared c.base 86 m86) _ (.Regidx 0) (.Regidx 12) 2 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 86 m86) = .ok 0#64 _ from rfl) (put12 _ _)
  let m87 := advanceRegister c.base 86 m86 .x12 (2#64)
  obtain ⟨h86,l87⟩ := l86.writeReg (j:=87) e .x12 (2#64) rfl (by decide) rfl ex86
  have r86 : Recorded c (event c.base 86) m86 m87 := h86.recorded rfl
  have src87 : m87.regs.get? .x19 = some ((c.buffers.pos c.q g)) := by
    simp (disch := decide) only [m87,m86,m85,m84,m83,m82,m81,m80,m79,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex87 := Observed.RISCV64.execute_addi (prepared c.base 87 m87) _ (.Regidx 19) (.Regidx 10) 0 _
    (reg19 _ _ ((prepare_read (by decide)).trans src87)) (put10 _ _)
  let m88 := advanceRegister c.base 87 m87 .x10 ((c.buffers.pos c.q g) + 0#64)
  obtain ⟨h87,l88⟩ := l87.writeReg (j:=88) e .x10 ((c.buffers.pos c.q g) + 0#64) rfl (by decide) rfl ex87
  have r87 : Recorded c (event c.base 87) m87 m88 := h87.recorded rfl
  have ex88 := Observed.RISCV64.execute_addi (prepared c.base 88 m88) _ (.Regidx 0) (.Regidx 11) 1 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 88 m88) = .ok 0#64 _ from rfl) (put11 _ _)
  let m89 := advanceRegister c.base 88 m88 .x11 (1#64)
  obtain ⟨h88,l89⟩ := l88.writeReg (j:=89) e .x11 (1#64) rfl (by decide) rfl ex88
  have r88 : Recorded c (event c.base 88) m88 m89 := h88.recorded rfl
  have src89 : m89.regs.get? .x22 = some (c.q.id) := by
    simp (disch := decide) only [m89,m88,m87,m86,m85,m84,m83,m82,m81,m80,m79,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex89 := Observed.RISCV64.execute_addi (prepared c.base 89 m89) _ (.Regidx 22) (.Regidx 13) 0 _
    (reg22 _ _ ((prepare_read (by decide)).trans src89)) (put13 _ _)
  let m90 := advanceRegister c.base 89 m89 .x13 (c.q.id + 0#64)
  obtain ⟨h89,l90⟩ := l89.writeReg (j:=90) e .x13 (c.q.id + 0#64) rfl (by decide) rfl ex89
  have r89 : Recorded c (event c.base 89) m89 m90 := h89.recorded rfl
  have ex90 := Observed.RISCV64.execute_addi (prepared c.base 90 m90) _ (.Regidx 0) (.Regidx 14) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 90 m90) = .ok 0#64 _ from rfl) (put14 _ _)
  let m91 := advanceRegister c.base 90 m90 .x14 (0#64)
  obtain ⟨h90,l91⟩ := l90.writeReg (j:=91) e .x14 (0#64) rfl (by decide) rfl ex90
  have r90 : Recorded c (event c.base 90) m90 m91 := h90.recorded rfl
  have ptr91 : m91.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m91,m90,m89,m88,m87,m86,m85,m84,m83,m82,m81,m80,m79,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have val91 : m91.regs.get? .x11 = some ((1#64)) := by
    simp (disch := decide) only [m91,m90,m89,m88,m87,m86,m85,m84,m83,m82,m81,m80,m79,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  let m92 := storeAdvanced p c.base 91 m91 (c.frame+112) ((1#64))
  have ok91 : c.writable (c.frame+112) := .inl ⟨112,by decide,by decide,rfl⟩
  obtain ⟨h91,l92⟩ := l91.store (j:=92) (word:=(1#64)) (ptr:=c.frame) (a:=c.frame+112) e
    (.Regidx 11) (.Regidx 2) 112 rfl ok91 (alignWrite e ok91) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr91))
    (reg11 _ _ ((prepare_read (by decide)).trans val91)) rfl
  have r91 : Recorded c (event c.base 91 (some (c.frame+112,8))) m91 m92 := by
    apply h91.recorded
    change event c.base 91 ((m91.regs.get? .x2).map (fun y => (y + (112#64),8))) = _
    rw [ptr91]; rfl
  have prior91 : Delta p c.rest t m91 := (Delta.refl p c.rest t).same rfl
  have delta91 : Delta p c.rest t m92 :=
    (Delta.set e prior91 ok91 (tailWord c 112 (by decide) (by decide)) ((1#64))).same rfl
  have ptr92 : m92.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m92,m91,m90,m89,m88,m87,m86,m85,m84,m83,m82,m81,m80,m79,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have val92 : m92.regs.get? .x12 = some ((2#64)) := by
    simp (disch := decide) only [m92,m91,m90,m89,m88,m87,m86,m85,m84,m83,m82,m81,m80,m79,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  let m93 := storeAdvanced p c.base 92 m92 (c.frame+120) ((2#64))
  have ok92 : c.writable (c.frame+120) := .inl ⟨120,by decide,by decide,rfl⟩
  obtain ⟨h92,l93⟩ := l92.store (j:=93) (word:=(2#64)) (ptr:=c.frame) (a:=c.frame+120) e
    (.Regidx 12) (.Regidx 2) 120 rfl ok92 (alignWrite e ok92) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr92))
    (reg12 _ _ ((prepare_read (by decide)).trans val92)) rfl
  have r92 : Recorded c (event c.base 92 (some (c.frame+120,8))) m92 m93 := by
    apply h92.recorded
    change event c.base 92 ((m92.regs.get? .x2).map (fun y => (y + (120#64),8))) = _
    rw [ptr92]; rfl
  have prior92 : Delta p c.rest t m92 := delta91.same rfl
  have delta92 : Delta p c.rest t m93 :=
    (Delta.set e prior92 ok92 (tailWord c 120 (by decide) (by decide)) ((2#64))).same rfl
  have ptr93 : m93.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m93,m92,m91,m90,m89,m88,m87,m86,m85,m84,m83,m82,m81,m80,m79,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have val93 : m93.regs.get? .x13 = some ((c.q.id + 0#64)) := by
    simp (disch := decide) only [m93,m92,m91,m90,m89,m88,m87,m86,m85,m84,m83,m82,m81,m80,m79,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  let m94 := storeAdvanced p c.base 93 m93 (c.frame+128) ((c.q.id + 0#64))
  have ok93 : c.writable (c.frame+128) := .inl ⟨128,by decide,by decide,rfl⟩
  obtain ⟨h93,l94⟩ := l93.store (j:=94) (word:=(c.q.id + 0#64)) (ptr:=c.frame) (a:=c.frame+128) e
    (.Regidx 13) (.Regidx 2) 128 rfl ok93 (alignWrite e ok93) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr93))
    (reg13 _ _ ((prepare_read (by decide)).trans val93)) rfl
  have r93 : Recorded c (event c.base 93 (some (c.frame+128,8))) m93 m94 := by
    apply h93.recorded
    change event c.base 93 ((m93.regs.get? .x2).map (fun y => (y + (128#64),8))) = _
    rw [ptr93]; rfl
  have prior93 : Delta p c.rest t m93 := delta92.same rfl
  have delta93 : Delta p c.rest t m94 :=
    (Delta.set e prior93 ok93 (tailWord c 128 (by decide) (by decide)) ((c.q.id + 0#64))).same rfl
  have ptr94 : m94.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m94,m93,m92,m91,m90,m89,m88,m87,m86,m85,m84,m83,m82,m81,m80,m79,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have val94 : m94.regs.get? .x14 = some ((0#64)) := by
    simp (disch := decide) only [m94,m93,m92,m91,m90,m89,m88,m87,m86,m85,m84,m83,m82,m81,m80,m79,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  let m95 := storeAdvanced p c.base 94 m94 (c.frame+136) ((0#64))
  have ok94 : c.writable (c.frame+136) := .inl ⟨136,by decide,by decide,rfl⟩
  obtain ⟨h94,l95⟩ := l94.store (j:=95) (word:=(0#64)) (ptr:=c.frame) (a:=c.frame+136) e
    (.Regidx 14) (.Regidx 2) 136 rfl ok94 (alignWrite e ok94) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr94))
    (reg14 _ _ ((prepare_read (by decide)).trans val94)) rfl
  have r94 : Recorded c (event c.base 94 (some (c.frame+136,8))) m94 m95 := by
    apply h94.recorded
    change event c.base 94 ((m94.regs.get? .x2).map (fun y => (y + (136#64),8))) = _
    rw [ptr94]; rfl
  have prior94 : Delta p c.rest t m94 := delta93.same rfl
  have delta94 : Delta p c.rest t m95 :=
    (Delta.set e prior94 ok94 (tailWord c 136 (by decide) (by decide)) ((0#64))).same rfl
  have ptr95 : m95.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m95,m94,m93,m92,m91,m90,m89,m88,m87,m86,m85,m84,m83,m82,m81,m80,m79,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have val95 : m95.regs.get? .x10 = some (((c.buffers.pos c.q g) + 0#64)) := by
    simp (disch := decide) only [m95,m94,m93,m92,m91,m90,m89,m88,m87,m86,m85,m84,m83,m82,m81,m80,m79,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  let m96 := storeAdvanced p c.base 95 m95 (c.frame+160) (((c.buffers.pos c.q g) + 0#64))
  have ok95 : c.writable (c.frame+160) := .inl ⟨160,by decide,by decide,rfl⟩
  obtain ⟨h95,l96⟩ := l95.store (j:=96) (word:=((c.buffers.pos c.q g) + 0#64)) (ptr:=c.frame) (a:=c.frame+160) e
    (.Regidx 10) (.Regidx 2) 160 rfl ok95 (alignWrite e ok95) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr95))
    (reg10 _ _ ((prepare_read (by decide)).trans val95)) rfl
  have r95 : Recorded c (event c.base 95 (some (c.frame+160,8))) m95 m96 := by
    apply h95.recorded
    change event c.base 95 ((m95.regs.get? .x2).map (fun y => (y + (160#64),8))) = _
    rw [ptr95]; rfl
  have prior95 : Delta p c.rest t m95 := delta94.same rfl
  have delta95 : Delta p c.rest t m96 :=
    (Delta.set e prior95 ok95 (tailWord c 160 (by decide) (by decide)) (((c.buffers.pos c.q g) + 0#64))).same rfl
  have src96 : m96.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,m86,m85,m84,m83,m82,m81,m80,m79,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex96 := Observed.RISCV64.execute_addi (prepared c.base 96 m96) _ (.Regidx 2) (.Regidx 10) 112 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src96)) (put10 _ _)
  let m97 := advanceRegister c.base 96 m96 .x10 (c.frame + 112#64)
  obtain ⟨h96,l97⟩ := l96.writeReg (j:=97) e .x10 (c.frame + 112#64) rfl (by decide) rfl ex96
  have r96 : Recorded c (event c.base 96) m96 m97 := h96.recorded rfl
  have src97 : m97.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m97,m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,m86,m85,m84,m83,m82,m81,m80,m79,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex97 := Observed.RISCV64.execute_addi (prepared c.base 97 m97) _ (.Regidx 2) (.Regidx 11) 120 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src97)) (put11 _ _)
  let m98 := advanceRegister c.base 97 m97 .x11 (c.frame + 120#64)
  obtain ⟨h97,l98⟩ := l97.writeReg (j:=98) e .x11 (c.frame + 120#64) rfl (by decide) rfl ex97
  have r97 : Recorded c (event c.base 97) m97 m98 := h97.recorded rfl
  have src98 : m98.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m98,m97,m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,m86,m85,m84,m83,m82,m81,m80,m79,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex98 := Observed.RISCV64.execute_addi (prepared c.base 98 m98) _ (.Regidx 2) (.Regidx 12) 128 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src98)) (put12 _ _)
  let m99 := advanceRegister c.base 98 m98 .x12 (c.frame + 128#64)
  obtain ⟨h98,l99⟩ := l98.writeReg (j:=99) e .x12 (c.frame + 128#64) rfl (by decide) rfl ex98
  have r98 : Recorded c (event c.base 98) m98 m99 := h98.recorded rfl
  have src99 : m99.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m99,m98,m97,m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,m86,m85,m84,m83,m82,m81,m80,m79,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex99 := Observed.RISCV64.execute_addi (prepared c.base 99 m99) _ (.Regidx 2) (.Regidx 13) 136 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src99)) (put13 _ _)
  let m100 := advanceRegister c.base 99 m99 .x13 (c.frame + 136#64)
  obtain ⟨h99,l100⟩ := l99.writeReg (j:=100) e .x13 (c.frame + 136#64) rfl (by decide) rfl ex99
  have r99 : Recorded c (event c.base 99) m99 m100 := h99.recorded rfl
  have src100 : m100.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m100,m99,m98,m97,m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,m86,m85,m84,m83,m82,m81,m80,m79,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex100 := Observed.RISCV64.execute_addi (prepared c.base 100 m100) _ (.Regidx 2) (.Regidx 14) 144 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src100)) (put14 _ _)
  let m101 := advanceRegister c.base 100 m100 .x14 (c.frame + 144#64)
  obtain ⟨h100,l101⟩ := l100.writeReg (j:=101) e .x14 (c.frame + 144#64) rfl (by decide) rfl ex100
  have r100 : Recorded c (event c.base 100) m100 m101 := h100.recorded rfl
  let m102 := enterD101 c.base m101
  obtain ⟨h101,st⟩ := transferD101 e l101
  have r101 : Recorded c (event c.base 101) m101 m102 := h101.recorded rfl
  have seg : Segment c.base c.caller t (traceAt c.base c.state c.frame c.request c.actions c.receipt c.q ⟨.openCall,g⟩) m102 := by
    unfold traceAt
    rw [code,if_pos choice]
    exact r77 (r78 (r79 (r80 (r81 (r82 (r83 (r84 (r85 (r86 (r87 (r88 (r89 (r90 (r91 (r92 (r93 (r94 (r95 (r96 (r97 (r98 (r99 (r100 (r101 (.done _)))))))))))))))))))))))))
  have regs : registers c m102 (Edge.dst c.q ⟨.openCall,g⟩) := by
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,True.intro⟩
    · simp (disch := decide) only [m102,m101,m100,m99,m98,m97,m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,m86,m85,m84,m83,m82,m81,m80,m79,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD101_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m102,m101,m100,m99,m98,m97,m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,m86,m85,m84,m83,m82,m81,m80,m79,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD101_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m102,m101,m100,m99,m98,m97,m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,m86,m85,m84,m83,m82,m81,m80,m79,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD101_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m102,m101,m100,m99,m98,m97,m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,m86,m85,m84,m83,m82,m81,m80,m79,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD101_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m102,m101,m100,m99,m98,m97,m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,m86,m85,m84,m83,m82,m81,m80,m79,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD101_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m102,m101,m100,m99,m98,m97,m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,m86,m85,m84,m83,m82,m81,m80,m79,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD101_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m102,m101,m100,m99,m98,m97,m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,m86,m85,m84,m83,m82,m81,m80,m79,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD101_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m102,m101,m100,m99,m98,m97,m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,m86,m85,m84,m83,m82,m81,m80,m79,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD101_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m102,m101,m100,m99,m98,m97,m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,m86,m85,m84,m83,m82,m81,m80,m79,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD101_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
  have args : Args (c.instanceAt ⟨.openCall,g⟩ (Job.header (opening c.q g))) m102 := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_,?_,?_⟩
    · change (enterD101 c.base m101).regs.get? .x1 = some (c.base+408)
      rw [enterD101,read_put_other _ _ _ _ (by decide),read_put,linkD101]
    · change m102.regs.get? .x2 = some (c.frame)
      simp (disch := decide) only [m102,m101,m100,m99,m98,m97,m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,m86,m85,m84,m83,m82,m81,m80,m79,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD101_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Addresses.body,Addresses.pos,Call.buffers] <;> rfl
    · change m102.regs.get? .x10 = some (c.frame+112)
      simp (disch := decide) only [m102,m101,m100,m99,m98,m97,m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,m86,m85,m84,m83,m82,m81,m80,m79,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD101_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Addresses.body,Addresses.pos,Call.buffers] <;> rfl
    · change m102.regs.get? .x11 = some (c.frame+112+8)
      rw [BitVec.add_assoc]
      simp (disch := decide) only [m102,m101,m100,m99,m98,m97,m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,m86,m85,m84,m83,m82,m81,m80,m79,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD101_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Addresses.body,Addresses.pos,Call.buffers] <;> rfl
    · change m102.regs.get? .x12 = some (c.frame+112+16)
      rw [BitVec.add_assoc]
      simp (disch := decide) only [m102,m101,m100,m99,m98,m97,m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,m86,m85,m84,m83,m82,m81,m80,m79,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD101_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Addresses.body,Addresses.pos,Call.buffers] <;> rfl
    · intro recVal _
      constructor
      · change m102.regs.get? .x13 = some (c.frame+112+24)
        rw [BitVec.add_assoc]
        simp (disch := decide) only [m102,m101,m100,m99,m98,m97,m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,m86,m85,m84,m83,m82,m81,m80,m79,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD101_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
      · change m102.regs.get? .x14 = some (c.frame+112+32)
        rw [BitVec.add_assoc]
        simp (disch := decide) only [m102,m101,m100,m99,m98,m97,m96,m95,m94,m93,m92,m91,m90,m89,m88,m87,m86,m85,m84,m83,m82,m81,m80,m79,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD101_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have back112 : loadWord p m102 (c.frame+112) = (1#64) := by
    erw [sameRead p (show m102.mem = (storeWord p m95 (c.frame+160) (((c.buffers.pos c.q g) + 0#64))).mem from rfl),stackAfter e _ _ ok95 112 160 (by decide) (by decide) rfl]
    erw [sameRead p (show m95.mem = (storeWord p m94 (c.frame+136) ((0#64))).mem from rfl),stackAfter e _ _ ok94 112 136 (by decide) (by decide) rfl]
    erw [sameRead p (show m94.mem = (storeWord p m93 (c.frame+128) ((c.q.id + 0#64))).mem from rfl),stackAfter e _ _ ok93 112 128 (by decide) (by decide) rfl]
    erw [sameRead p (show m93.mem = (storeWord p m92 (c.frame+120) ((2#64))).mem from rfl),stackAfter e _ _ ok92 112 120 (by decide) (by decide) rfl]
    rw [sameRead p (show m92.mem = (storeWord p m91 (c.frame+112) ((1#64))).mem from rfl)]
    exact latest e m91 ok91 ((1#64))
  have back120 : loadWord p m102 (c.frame+120) = (2#64) := by
    erw [sameRead p (show m102.mem = (storeWord p m95 (c.frame+160) (((c.buffers.pos c.q g) + 0#64))).mem from rfl),stackAfter e _ _ ok95 120 160 (by decide) (by decide) rfl]
    erw [sameRead p (show m95.mem = (storeWord p m94 (c.frame+136) ((0#64))).mem from rfl),stackAfter e _ _ ok94 120 136 (by decide) (by decide) rfl]
    erw [sameRead p (show m94.mem = (storeWord p m93 (c.frame+128) ((c.q.id + 0#64))).mem from rfl),stackAfter e _ _ ok93 120 128 (by decide) (by decide) rfl]
    rw [sameRead p (show m93.mem = (storeWord p m92 (c.frame+120) ((2#64))).mem from rfl)]
    exact latest e m92 ok92 ((2#64))
  have back128 : loadWord p m102 (c.frame+128) = (c.q.id + 0#64) := by
    erw [sameRead p (show m102.mem = (storeWord p m95 (c.frame+160) (((c.buffers.pos c.q g) + 0#64))).mem from rfl),stackAfter e _ _ ok95 128 160 (by decide) (by decide) rfl]
    erw [sameRead p (show m95.mem = (storeWord p m94 (c.frame+136) ((0#64))).mem from rfl),stackAfter e _ _ ok94 128 136 (by decide) (by decide) rfl]
    rw [sameRead p (show m94.mem = (storeWord p m93 (c.frame+128) ((c.q.id + 0#64))).mem from rfl)]
    exact latest e m93 ok93 ((c.q.id + 0#64))
  have back136 : loadWord p m102 (c.frame+136) = (0#64) := by
    erw [sameRead p (show m102.mem = (storeWord p m95 (c.frame+160) (((c.buffers.pos c.q g) + 0#64))).mem from rfl),stackAfter e _ _ ok95 136 160 (by decide) (by decide) rfl]
    rw [sameRead p (show m95.mem = (storeWord p m94 (c.frame+136) ((0#64))).mem from rfl)]
    exact latest e m94 ok94 ((0#64))
  have back160 : loadWord p m102 (c.frame+160) = ((c.buffers.pos c.q g) + 0#64) := by
    rw [sameRead p (show m102.mem = (storeWord p m95 (c.frame+160) (((c.buffers.pos c.q g) + 0#64))).mem from rfl)]
    exact latest e m95 ok95 (((c.buffers.pos c.q g) + 0#64))
  have pack : packed (c.instanceAt ⟨.openCall,g⟩ (Job.header (opening c.q g))) (loadWord p m102) c.buffers.args := by
    have arg : c.buffers.args = c.frame+112 := rfl
    simp only [packed,Call.instanceAt,context,arg,BitVec.add_assoc,
      show (112 : Word)+8 = 120 by decide,show (112 : Word)+16 = 128 by decide,
      show (112 : Word)+24 = 136 by decide]
    rw [back112,back120,back128,back136]
    simp [Record.header,opening,grant,writing]
    exact choice
  have frameOut : Frame c p s m102 := f.more e st (delta95.same rfl)
  have same : Agree p c.scratch (beforeCall c p s rs ⟨.openCall,g⟩) m102 := by
    rw [modelCall]
    exact Delta.same (P:=c.scratch) (((((agree.localStore (localWord e 112 (by decide) (by decide)) ((1#64))).localStore (localWord e 120 (by decide) (by decide)) ((2#64))).localStore (localWord e 128 (by decide) (by decide)) ((c.q.id + 0#64))).localStore (localWord e 136 (by decide) (by decide)) ((0#64))).localStore (localWord e 160 (by decide) (by decide)) (((c.buffers.pos c.q g) + 0#64))) rfl
  have pos : ∀ r, (Job.header (opening c.q g)) = .header r → loadWord p m102 (c.buffers.args+48) = c.buffers.pos c.q g := by
    intro r eq
    simpa [Call.buffers,BitVec.add_assoc] using back160
  obtain ⟨u,call,next⟩ := continueCall e path ok (j:=(Job.header (opening c.q g))) rfl frameOut regs args pack pos same
  exact ⟨u,⟨m102,seg,call⟩,next⟩

end Libp2p.YamuxEmit.RISCV64
