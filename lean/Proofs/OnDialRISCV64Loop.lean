import Proofs.OnDialRISCV64Byte
noncomputable section
namespace Libp2p.OnDial.RISCV64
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



theorem roundID (e : Boundary c p s) (l : Live c p s t 48)
    (h : Delta p c.rest (spills c p s) t) (nz : offset c.q ≠ 0)
    (i : Nat) (hi : i < c.q.idLen) (x2 : t.regs.get? .x2 = some (c.frame))
    (x5 : t.regs.get? .x5 = some (c.row))
    (x10 : t.regs.get? .x10 = some (c.state))
    (x11 : t.regs.get? .x11 = some (c.request))
    (x12 : t.regs.get? .x12 = some (c.actions))
    (x13 : t.regs.get? .x13 = some (offset c.q))
    (x14 : t.regs.get? .x14 = some (word c.q.count))
    (x15 : t.regs.get? .x15 = some (c.dest))
    (x16 : t.regs.get? .x16 = some (word (room c.q)))
    (x17 : t.regs.get? .x17 = some (word (i+1))) :
    ∃ u, SegmentAt c t (loopPath c i) u ∧ Live c p s u 48 ∧
      u.mem = (writeByte p t (c.row+word i+80) (c.q.expected i)).mem ∧ u.regs.get? .x2 = some (c.frame) ∧
      u.regs.get? .x5 = some (c.row) ∧
      u.regs.get? .x10 = some (c.state) ∧
      u.regs.get? .x11 = some (c.request) ∧
      u.regs.get? .x12 = some (c.actions) ∧
      u.regs.get? .x13 = some (offset c.q) ∧
      u.regs.get? .x14 = some (word c.q.count) ∧
      u.regs.get? .x15 = some (c.dest) ∧
      u.regs.get? .x16 = some (word (room c.q)) ∧
      u.regs.get? .x17 = some (word i) := by
  let m48 := t
  have l48 := l

  have bound := e.valid.bounded
  have ne : word (i+1) ≠ 0#64 := by
    intro eq
    have := congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at this
    change i+1 = 0 at this
    omega
  have test := branch48 e l x17
  dsimp only at test
  rw [if_neg ne] at test
  let m49 := proceed c.base 48 t
  obtain ⟨h48,l49⟩ := l.fall (j:=49) e rfl test
  have r48 : Recorded c (event c.base 48) m48 m49 := h48.recorded rfl
  have sub : word (i+1) + sign_extend (m:=64) (4095 : BitVec 12) = word i := by
    rw [word,BitVec.ofNat_add,BitVec.add_assoc]
    exact BitVec.add_zero _
  have ex49 := Observed.RISCV64.execute_addi (prepared c.base 49 m49) _ (.Regidx 17) (.Regidx 17) 4095 _
    (reg17 _ _ ((prepare_read (by decide)).trans ((proceeded _ _ _ _ (by decide) (by decide)).trans x17))) (put17 _ _)
  rw [sub] at ex49
  let m50 := advanceRegister c.base 49 m49 .x17 (word i)
  obtain ⟨h49,l50⟩ := l49.writeReg (j:=50) e .x17 (word i) rfl (by decide) rfl ex49
  have r49 : Recorded c (event c.base 49) m49 m50 := h49.recorded rfl
  have lhs50 : m50.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m50,m49,m48,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x10,x11,x12,x13,x14,x15,x16,x17,BitVec.add_zero]
  have rhs50 : m50.regs.get? .x17 = some (word i) := by
    simp (disch := decide) only [m50,m49,m48,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x10,x11,x12,x13,x14,x15,x16,x17,BitVec.add_zero]
  have ex50 := Observed.RISCV64.execute_add (prepared c.base 50 m50) _ (.Regidx 17) (.Regidx 11) (.Regidx 7) _ _
    (reg11 _ _ ((prepare_read (by decide)).trans lhs50)) (reg17 _ _ ((prepare_read (by decide)).trans rhs50)) (put7 _ _)
  let m51 := advanceRegister c.base 50 m50 .x7 (c.request+word i)
  obtain ⟨h50,l51⟩ := l50.writeReg (j:=51) e .x7 (c.request+word i) rfl (by decide) rfl ex50
  have r50 : Recorded c (event c.base 50) m50 m51 := h50.recorded rfl

  let m52 := advanceRegister c.base 51 m51 .x6 ((c.q.expected i).setWidth 64)
  have d51 : Delta p c.rest (spills c p s) m51 := h
  obtain ⟨r51,l52⟩ := byteRead e l51 hi (advance_known _ _ _ _ _ (by decide)) d51
  have lhs52 : m52.regs.get? .x5 = some (c.row) := by
    simp (disch := decide) only [m52,m51,m50,m49,m48,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x10,x11,x12,x13,x14,x15,x16,x17,BitVec.add_zero]
  have rhs52 : m52.regs.get? .x17 = some (word i) := by
    simp (disch := decide) only [m52,m51,m50,m49,m48,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x10,x11,x12,x13,x14,x15,x16,x17,BitVec.add_zero]
  have ex52 := Observed.RISCV64.execute_add (prepared c.base 52 m52) _ (.Regidx 17) (.Regidx 5) (.Regidx 7) _ _
    (reg5 _ _ ((prepare_read (by decide)).trans lhs52)) (reg17 _ _ ((prepare_read (by decide)).trans rhs52)) (put7 _ _)
  let m53 := advanceRegister c.base 52 m52 .x7 (c.row+word i)
  obtain ⟨h52,l53⟩ := l52.writeReg (j:=53) e .x7 (c.row+word i) rfl (by decide) rfl ex52
  have r52 : Recorded c (event c.base 52) m52 m53 := h52.recorded rfl

  let m54 := stored c p m53 (c.row+word i+80) (c.q.expected i)
  have d53 : Delta p c.rest (spills c p s) m53 := h
  have data : m53.regs.get? .x6 = some ((c.q.expected i).setWidth 64) := by
    simp (disch := decide) only [m53,m52,advance_other,advance_known]
  obtain ⟨r53,l54⟩ := byteWrite e l53 hi nz (advance_known _ _ _ _ _ (by decide)) data d53
  let m55 := redirect c.base 54 48 m54
  obtain ⟨h54,l55⟩ := l54.taken (j:=48) e (jump54 e l54)
  have r54 : Recorded c (event c.base 54) m54 m55 := h54.recorded rfl
  refine ⟨m55,r48 (r49 (r50 (r51 (r52 (r53 (r54 (.done _))))))),l55,rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m55,m54,m53,m52,m51,m50,m49,m48,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x10,x11,x12,x13,x14,x15,x16,x17,afterStore,BitVec.add_zero]

end Libp2p.OnDial.RISCV64
