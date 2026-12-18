import Proofs.MplexEmitDecimal
import Proofs.MplexEmitRISCV64Loop
import Proofs.MplexEmitRISCV64Branch
noncomputable section
namespace Libp2p.MplexEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


open SeenFind (AtByte)
open MsPut.RISCV64 (writeByte)
open IdxFind.RISCV64 (reg28 put28 reg29 put29 reg30 put30 reg31 put31)
variable {m n : Machine} {rs : List Record} {z : Spot}

private theorem div10 (m t : Machine) (left right dest : regidx) (x : Address)
    (l : (rX_bits left).run m = .ok x m)
    (r : (rX_bits right).run m = .ok 10#64 m)
    (h : (wX_bits dest (x / 10#64)).run m = .ok () t) :
    (execute_DIV right left dest true).run m = .ok (.Retire_Success ()) t := by
  have raw (a : Address) :
      to_bits_truncate (l:=64) (Int.tdiv (Sail.BitVec.toNatInt a) (Sail.BitVec.toNatInt (10#64))) =
      a / 10#64 := by
    change (BitVec.ofInt 65 (↑(a.toNat / 10))).extractLsb' 0 64 = _
    apply BitVec.eq_of_toNat_eq
    have small := Nat.lt_of_le_of_lt (Nat.div_le_self a.toNat 10) a.isLt
    simp only [BitVec.extractLsb'_toNat,Nat.shiftRight_zero,BitVec.toNat_ofInt,BitVec.toNat_udiv]
    change _ = a.toNat / 10
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    exact Nat.mod_eq_of_lt small
  simp only [execute_DIV,run_bind,l,r,if_true,show LeanRV64D.Functions.not true = false by rfl,Bool.not_true,Bool.false_and,
    Bool.false_eq_true,if_false,show (Sail.BitVec.toNatInt (10#64) == 0) = false by decide,
    raw,h,RETIRE_SUCCESS]
  rfl

private theorem mod10 (m t : Machine) (left right dest : regidx) (x : Address)
    (l : (rX_bits left).run m = .ok x m)
    (r : (rX_bits right).run m = .ok 10#64 m)
    (h : (wX_bits dest (x % 10#64)).run m = .ok () t) :
    (execute_REM right left dest true).run m = .ok (.Retire_Success ()) t := by
  have raw (a : Address) :
      to_bits_truncate (l:=64) (Int.tmod (Sail.BitVec.toNatInt a) (Sail.BitVec.toNatInt (10#64))) =
      a % 10#64 := by
    change (BitVec.ofInt 65 (↑(a.toNat % 10))).extractLsb' 0 64 = _
    apply BitVec.eq_of_toNat_eq
    have small := Nat.lt_of_le_of_lt (Nat.mod_le a.toNat 10) a.isLt
    simp only [BitVec.extractLsb'_toNat,Nat.shiftRight_zero,BitVec.toNat_ofInt,BitVec.toNat_umod]
    change _ = a.toNat % 10
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    exact Nat.mod_eq_of_lt small
  simp only [execute_REM,run_bind,l,r,if_true,show LeanRV64D.Functions.not true = false by rfl,Bool.not_true,Bool.false_and,
    Bool.false_eq_true,if_false,show (Sail.BitVec.toNatInt (10#64) == 0) = false by decide,
    raw,h,RETIRE_SUCCESS]
  rfl

def atDigit (c : Call) (g : Cursor) (done : Bool) (j : Nat) (v : Word) (t : Machine) :=
  t.regs.get? .PC = some (sitePC c.base (if done then 52 else 44)) ∧
  t.regs.get? .x2 = some (c.frame) ∧
  t.regs.get? .x9 = some ((c.actions+c.q.skip)) ∧
  t.regs.get? .x18 = some ((c.buffers.stream c.q)) ∧
  t.regs.get? .x20 = some ((c.actions+c.q.skip+c.q.capacity)) ∧
  t.regs.get? .x21 = some (g.flags) ∧
  t.regs.get? .x22 = some (c.q.id) ∧
  t.regs.get? .x25 = some (c.state) ∧
  t.regs.get? .x26 = some (c.receipt) ∧
  t.regs.get? .x19 = some ((c.buffers.pos c.q g)) ∧
  t.regs.get? .x23 = some (0#64) ∧
  t.regs.get? .x24 = some ((word j)) ∧
  t.regs.get? .x5 = some (v) ∧
  t.regs.get? .x7 = some (10#64) ∧
  t.regs.get? .x30 = some ((c.frame+112))

theorem digitLocal (e : Boundary c p s) (j : Nat) (hj : j < 20) :
    c.localMem.Contains (c.frame+112+word j) := by
  rw [show c.frame+112+word j = address c.frame (112+j) by simp [address,word,BitVec.ofNat_add,BitVec.add_assoc]]
  exact region_contains_offset _ e.frameValid _ (by change _ < 224; omega)

theorem digitStep (e : Boundary c p s) (g : Cursor)
    (a : Word) (j : Nat) (v : Word) (bound : j < 20)
    (f : Frame c p s t) (atLoop : atDigit c g false j v t) :
    ∃ y, Segment c.base c.caller t (block c.base c.state c.frame c.request c.actions c.receipt c.q g a (c.frame+112+word j) [44, 45, 46, 47, 48, 49, 50, 51]) y ∧
      y.mem = (writeByte p t (c.frame+112+word j) (decimal v)).mem ∧ Frame c p s y ∧
      atDigit c g (decide (v/10 = 0)) (j+1) (v/10) y := by
  obtain ⟨pc,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30⟩ := atLoop
  have l44 : Live c p s t 44 := f.live e pc
  let m44 := t
  have left44 : m44.regs.get? .x5 = some (v) := by
    simp (disch := decide) only [m44,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30] <;> rfl
  have right44 : m44.regs.get? .x7 = some (10#64) := by
    simp (disch := decide) only [m44,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30] <;> rfl
  have ex44 := div10 (prepared c.base 44 m44) _ (.Regidx 5) (.Regidx 7) (.Regidx 28) v
    (reg5 _ _ ((prepare_read (by decide)).trans left44)) (reg7 _ _ ((prepare_read (by decide)).trans right44)) (put28 _ _)
  let m45 := advanceRegister c.base 44 m44 .x28 (v / 10#64)
  obtain ⟨h44,l45⟩ := l44.writeReg (j:=45) e .x28 (v / 10#64) rfl (by decide) rfl ex44
  have r44 : Recorded c (event c.base 44) m44 m45 := h44.recorded rfl
  have left45 : m45.regs.get? .x5 = some (v) := by
    simp (disch := decide) only [m45,m44,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30] <;> rfl
  have right45 : m45.regs.get? .x7 = some (10#64) := by
    simp (disch := decide) only [m45,m44,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30] <;> rfl
  have ex45 := mod10 (prepared c.base 45 m45) _ (.Regidx 5) (.Regidx 7) (.Regidx 29) v
    (reg5 _ _ ((prepare_read (by decide)).trans left45)) (reg7 _ _ ((prepare_read (by decide)).trans right45)) (put29 _ _)
  let m46 := advanceRegister c.base 45 m45 .x29 (v % 10#64)
  obtain ⟨h45,l46⟩ := l45.writeReg (j:=46) e .x29 (v % 10#64) rfl (by decide) rfl ex45
  have r45 : Recorded c (event c.base 45) m45 m46 := h45.recorded rfl
  have src46 : m46.regs.get? .x29 = some ((v % 10#64)) := by
    simp (disch := decide) only [m46,m45,m44,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30] <;> rfl
  have ex46 := Observed.RISCV64.execute_addi (prepared c.base 46 m46) _ (.Regidx 29) (.Regidx 29) 48 _
    (reg29 _ _ ((prepare_read (by decide)).trans src46)) (put29 _ _)
  let m47 := advanceRegister c.base 46 m46 .x29 ((v % 10#64) + 48#64)
  obtain ⟨h46,l47⟩ := l46.writeReg (j:=47) e .x29 ((v % 10#64) + 48#64) rfl (by decide) rfl ex46
  have r46 : Recorded c (event c.base 46) m46 m47 := h46.recorded rfl
  have lhs47 : m47.regs.get? .x30 = some ((c.frame+112)) := by
    simp (disch := decide) only [m47,m46,m45,m44,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30] <;> rfl
  have rhs47 : m47.regs.get? .x24 = some ((word j)) := by
    simp (disch := decide) only [m47,m46,m45,m44,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30] <;> rfl
  have ex47 := Observed.RISCV64.execute_add (prepared c.base 47 m47) _ (.Regidx 24) (.Regidx 30) (.Regidx 31) _ _
    (reg30 _ _ ((prepare_read (by decide)).trans lhs47)) (reg24 _ _ ((prepare_read (by decide)).trans rhs47)) (put31 _ _)
  let m48 := advanceRegister c.base 47 m47 .x31 ((c.frame+112) + (word j))
  obtain ⟨h47,l48⟩ := l47.writeReg (j:=48) e .x31 ((c.frame+112) + (word j)) rfl (by decide) rfl ex47
  have r47 : Recorded c (event c.base 47) m47 m48 := h47.recorded rfl
  have ptr48 : m48.regs.get? .x31 = some (((c.frame+112) + (word j))) := by
    simp (disch := decide) only [m48,m47,m46,m45,m44,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30] <;> rfl
  have val48 : m48.regs.get? .x29 = some (((v % 10#64) + 48#64)) := by
    simp (disch := decide) only [m48,m47,m46,m45,m44,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30] <;> rfl

  let m49 := storedByte c p 48 m48 (c.frame+112+word j) (decimal v)
  obtain ⟨r48,l49⟩ := storeDigitByte (j:=49) e l48 0 rfl rfl ptr48 (digitLocal e j bound)
    (show c.frame+112+word j + 0#64 = _ by simp) val48
  have src49 : m49.regs.get? .x24 = some ((word j)) := by
    simp (disch := decide) only [m49,m48,m47,m46,m45,m44,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30] <;> rfl
  have ex49 := Observed.RISCV64.execute_addi (prepared c.base 49 m49) _ (.Regidx 24) (.Regidx 24) 1 _
    (reg24 _ _ ((prepare_read (by decide)).trans src49)) (put24 _ _)
  let m50 := advanceRegister c.base 49 m49 .x24 ((word j) + 1#64)
  obtain ⟨h49,l50⟩ := l49.writeReg (j:=50) e .x24 ((word j) + 1#64) rfl (by decide) rfl ex49
  have r49 : Recorded c (event c.base 49) m49 m50 := h49.recorded rfl
  have src50 : m50.regs.get? .x28 = some ((v / 10#64)) := by
    simp (disch := decide) only [m50,m49,m48,m47,m46,m45,m44,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30] <;> rfl
  have ex50 := Observed.RISCV64.execute_addi (prepared c.base 50 m50) _ (.Regidx 28) (.Regidx 5) 0 _
    (reg28 _ _ ((prepare_read (by decide)).trans src50)) (put5 _ _)
  let m51 := advanceRegister c.base 50 m50 .x5 ((v / 10#64) + 0#64)
  obtain ⟨h50,l51⟩ := l50.writeReg (j:=51) e .x5 ((v / 10#64) + 0#64) rfl (by decide) rfl ex50
  have r50 : Recorded c (event c.base 50) m50 m51 := h50.recorded rfl
  have inside : c.rest (c.frame+112+word j) :=
    .inl ⟨112+j,by omega,by omega,by simp [address,word,BitVec.ofNat_add,BitVec.add_assoc]⟩
  have d : Delta p c.rest t (writeByte p t (c.frame+112+word j) (decimal v)) :=
    ChunkTake.RISCV64.Delta.byte (ChunkTake.RISCV64.Delta.refl _ _ _) inside _
  by_cases hz : v/10#64 = 0#64
  · have lhs51 : m51.regs.get? .x5 = some (((v / 10#64) + 0#64)) := by
      simp (disch := decide) only [m51,m50,m49,m48,m47,m46,m45,m44,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30] <;> rfl
    have br51 := branch51 e l51 lhs51
    dsimp only at br51
    have test51 : ¬(((v / 10#64) + 0#64) ≠ 0#64) := by simpa using hz
    erw [if_neg test51] at br51
    let m52 := proceed c.base 51 m51
    obtain ⟨h51,l52⟩ := l51.fall (j:=52) e rfl br51
    have r51 : Recorded c (event c.base 51) m51 m52 := h51.recorded rfl
    have seg : Segment c.base c.caller t (block c.base c.state c.frame c.request c.actions c.receipt c.q g a (c.frame+112+word j) [44, 45, 46, 47, 48, 49, 50, 51]) m52 :=
      r44 (r45 (r46 (r47 (r48 (r49 (r50 (r51 (.done _))))))))
    refine ⟨m52,seg,rfl,f.more e l52.stable (d.same rfl),?_⟩
    have pc' : (if decide (v/10 = 0) then 52 else 44 : Fin 168) = 52 := by
      change (if decide (v/10#64 = 0#64) then _ else _) = _
      simp [hz]
    unfold atDigit
    rw [pc']
    refine ⟨l52.pc,?_⟩
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
    · simp (disch := decide) only [m52,m51,m50,m49,m48,m47,m46,m45,m44,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30,word,BitVec.ofNat_add,BitVec.ofNat_one] <;> rfl
    · simp (disch := decide) only [m52,m51,m50,m49,m48,m47,m46,m45,m44,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30,word,BitVec.ofNat_add,BitVec.ofNat_one] <;> rfl
    · simp (disch := decide) only [m52,m51,m50,m49,m48,m47,m46,m45,m44,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30,word,BitVec.ofNat_add,BitVec.ofNat_one] <;> rfl
    · simp (disch := decide) only [m52,m51,m50,m49,m48,m47,m46,m45,m44,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30,word,BitVec.ofNat_add,BitVec.ofNat_one] <;> rfl
    · simp (disch := decide) only [m52,m51,m50,m49,m48,m47,m46,m45,m44,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30,word,BitVec.ofNat_add,BitVec.ofNat_one] <;> rfl
    · simp (disch := decide) only [m52,m51,m50,m49,m48,m47,m46,m45,m44,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30,word,BitVec.ofNat_add,BitVec.ofNat_one] <;> rfl
    · simp (disch := decide) only [m52,m51,m50,m49,m48,m47,m46,m45,m44,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30,word,BitVec.ofNat_add,BitVec.ofNat_one] <;> rfl
    · simp (disch := decide) only [m52,m51,m50,m49,m48,m47,m46,m45,m44,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30,word,BitVec.ofNat_add,BitVec.ofNat_one] <;> rfl
    · simp (disch := decide) only [m52,m51,m50,m49,m48,m47,m46,m45,m44,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30,word,BitVec.ofNat_add,BitVec.ofNat_one] <;> rfl
    · simp (disch := decide) only [m52,m51,m50,m49,m48,m47,m46,m45,m44,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30,word,BitVec.ofNat_add,BitVec.ofNat_one] <;> rfl
    · simp (disch := decide) only [m52,m51,m50,m49,m48,m47,m46,m45,m44,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30,word,BitVec.ofNat_add,BitVec.ofNat_one] <;> rfl
    · simp (disch := decide) only [m52,m51,m50,m49,m48,m47,m46,m45,m44,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30,word,BitVec.ofNat_add,BitVec.ofNat_one] <;> rfl
    · simp (disch := decide) only [m52,m51,m50,m49,m48,m47,m46,m45,m44,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30,word,BitVec.ofNat_add,BitVec.ofNat_one] <;> rfl
    · simp (disch := decide) only [m52,m51,m50,m49,m48,m47,m46,m45,m44,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30,word,BitVec.ofNat_add,BitVec.ofNat_one] <;> rfl
  · have lhs51 : m51.regs.get? .x5 = some (((v / 10#64) + 0#64)) := by
      simp (disch := decide) only [m51,m50,m49,m48,m47,m46,m45,m44,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30] <;> rfl
    have br51 := branch51 e l51 lhs51
    dsimp only at br51
    have test51 : ((v / 10#64) + 0#64) ≠ 0#64 := by simpa using hz
    erw [if_pos test51] at br51
    let m53 := redirect c.base 51 44 m51
    obtain ⟨h51,l53⟩ := l51.taken (j:=44) e br51
    have r51 : Recorded c (event c.base 51) m51 m53 := h51.recorded rfl
    have seg : Segment c.base c.caller t (block c.base c.state c.frame c.request c.actions c.receipt c.q g a (c.frame+112+word j) [44, 45, 46, 47, 48, 49, 50, 51]) m53 :=
      r44 (r45 (r46 (r47 (r48 (r49 (r50 (r51 (.done _))))))))
    refine ⟨m53,seg,rfl,f.more e l53.stable (d.same rfl),?_⟩
    have pc' : (if decide (v/10 = 0) then 52 else 44 : Fin 168) = 44 := by
      change (if decide (v/10#64 = 0#64) then _ else _) = _
      simp [hz]
    unfold atDigit
    rw [pc']
    refine ⟨l53.pc,?_⟩
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
    · simp (disch := decide) only [m53,m51,m50,m49,m48,m47,m46,m45,m44,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30,word,BitVec.ofNat_add,BitVec.ofNat_one] <;> rfl
    · simp (disch := decide) only [m53,m51,m50,m49,m48,m47,m46,m45,m44,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30,word,BitVec.ofNat_add,BitVec.ofNat_one] <;> rfl
    · simp (disch := decide) only [m53,m51,m50,m49,m48,m47,m46,m45,m44,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30,word,BitVec.ofNat_add,BitVec.ofNat_one] <;> rfl
    · simp (disch := decide) only [m53,m51,m50,m49,m48,m47,m46,m45,m44,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30,word,BitVec.ofNat_add,BitVec.ofNat_one] <;> rfl
    · simp (disch := decide) only [m53,m51,m50,m49,m48,m47,m46,m45,m44,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30,word,BitVec.ofNat_add,BitVec.ofNat_one] <;> rfl
    · simp (disch := decide) only [m53,m51,m50,m49,m48,m47,m46,m45,m44,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30,word,BitVec.ofNat_add,BitVec.ofNat_one] <;> rfl
    · simp (disch := decide) only [m53,m51,m50,m49,m48,m47,m46,m45,m44,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30,word,BitVec.ofNat_add,BitVec.ofNat_one] <;> rfl
    · simp (disch := decide) only [m53,m51,m50,m49,m48,m47,m46,m45,m44,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30,word,BitVec.ofNat_add,BitVec.ofNat_one] <;> rfl
    · simp (disch := decide) only [m53,m51,m50,m49,m48,m47,m46,m45,m44,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30,word,BitVec.ofNat_add,BitVec.ofNat_one] <;> rfl
    · simp (disch := decide) only [m53,m51,m50,m49,m48,m47,m46,m45,m44,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30,word,BitVec.ofNat_add,BitVec.ofNat_one] <;> rfl
    · simp (disch := decide) only [m53,m51,m50,m49,m48,m47,m46,m45,m44,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30,word,BitVec.ofNat_add,BitVec.ofNat_one] <;> rfl
    · simp (disch := decide) only [m53,m51,m50,m49,m48,m47,m46,m45,m44,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30,word,BitVec.ofNat_add,BitVec.ofNat_one] <;> rfl
    · simp (disch := decide) only [m53,m51,m50,m49,m48,m47,m46,m45,m44,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30,word,BitVec.ofNat_add,BitVec.ofNat_one] <;> rfl
    · simp (disch := decide) only [m53,m51,m50,m49,m48,m47,m46,m45,m44,advance_known,advance_other,store_other,storedByte_other,proceeded,redirected,BitVec.add_zero,k2,k9,k18,k20,k21,k22,k25,k26,k19,k23,k24,k5,k7,k30,word,BitVec.ofNat_add,BitVec.ofNat_one] <;> rfl

end Libp2p.MplexEmit.RISCV64
