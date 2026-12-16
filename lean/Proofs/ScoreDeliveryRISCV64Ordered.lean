import Proofs.ScoreDeliveryRISCV64Reload
noncomputable section
namespace Libp2p.ScoreDelivery.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



variable {m : Machine} {a cap mask old x : Word} {f : Controls}

theorem flipped (x cap : Word) (hx : nan x = false) (hc : nan cap = false) :
    minimum .riscv64 x cap = if less cap x then cap else x := by
  simp only [minimum,hx,hc,Bool.or_false,Bool.false_eq_true,if_false]
  have le := keyCmp x cap
  have ge := keyCmp cap x
  cases a1 : less x cap <;> cases a2 : less cap x <;> try rfl
  · have eq : (key x).toInt = (key cap).toInt := Int.le_antisymm (ge.mpr a2) (le.mpr a1)
    rw [keyInt,keyInt,BehaviourPenalty.ARM64.magnitudeNat,BehaviourPenalty.ARM64.magnitudeNat] at eq
    change cap = x
    apply BitVec.eq_of_toNat_eq
    have bx := x.isLt
    have bc := cap.isLt
    simp only [BitVec.msb_eq_true_iff_two_mul_ge] at eq
    split at eq <;> split at eq <;> omega
  · have h1 : ¬ (key cap).toInt ≤ (key x).toInt := fun he => by rw [le.mp he] at a1; contradiction
    have h2 : ¬ (key x).toInt ≤ (key cap).toInt := fun he => by rw [ge.mp he] at a2; contradiction
    omega

theorem ordered (e : Boundary c p s) (aok : c.counter a)
    (h : StateAt c p s t 51 (storeWord p m a x) f mask)
    (addr : t.regs.get? .x10 = some a) (limit : t.regs.get? .x13 = some cap)
    (val : t.regs.get? .x14 = some x) (hx : nan x = false) (hc : nan cap = false) :
    ∃ u, Segment c.base c.caller t (orderedPath c a x cap) u ∧
      StateAt c p s u 68 (storeWord p m a (minimum .riscv64 x cap)) f mask := by
  obtain ⟨l51,sp,mem,ctl,slots⟩ := h
  let m51 := t
  have src51 : m51.regs.get? .x13 = some (cap) := by
    exact limit
  let m52 := advanceRegister c.base 51 m51 .x15 (SeenTail.signMask (cap))
  have ex51 := SeenTail.RISCV64.execute_srai63 (prepared c.base 51 m51)
    _ (.Regidx 13) (.Regidx 15) _
    (reg13 _ _ ((prepare_read (by decide)).trans src51)) (put15 _ _)
  obtain ⟨h51,l52⟩ := l51.writeReg (j:=52) e .x15 (SeenTail.signMask (cap)) rfl (by decide) rfl ex51
  have r51 : Recorded c (event c.base 51) m51 m52 := h51.recorded rfl
  have src52 : m52.regs.get? .x15 = some (SeenTail.signMask cap) := by
    simp (disch := decide) only [m52,m51,go_other,advance_other,advance_known,store_other,proceeded,redirected,addr,limit,val,sp]
  let m53 := advanceRegister c.base 52 m52 .x15 ((SeenTail.signMask cap) >>> (1 : Nat))
  have ex52 := execute_srli (prepared c.base 52 m52)
    _ (.Regidx 15) (.Regidx 15) _
    (reg15 _ _ ((prepare_read (by decide)).trans src52)) (put15 _ _)
  obtain ⟨h52,l53⟩ := l52.writeReg (j:=53) e .x15 ((SeenTail.signMask cap) >>> (1 : Nat)) rfl (by decide) rfl ex52
  have r52 : Recorded c (event c.base 52) m52 m53 := h52.recorded rfl
  have lhs53 : m53.regs.get? .x13 = some (cap) := by
    simp (disch := decide) only [m53,m52,m51,go_other,advance_other,advance_known,store_other,proceeded,redirected,addr,limit,val,sp]
  have rhs53 : m53.regs.get? .x15 = some (SeenTail.signMask cap >>> (1 : Nat)) := by
    simp (disch := decide) only [m53,m52,m51,go_other,advance_other,advance_known,store_other,proceeded,redirected,addr,limit,val,sp]
  let m54 := advanceRegister c.base 53 m53 .x15 (key cap)
  have ex53 := HeapFree.RISCV64.execute_xor (prepared c.base 53 m53) _
    (.Regidx 15) (.Regidx 13) (.Regidx 15) _ _
    (reg13 _ _ ((prepare_read (by decide)).trans lhs53)) (reg15 _ _ ((prepare_read (by decide)).trans rhs53)) (put15 _ _)
  obtain ⟨h53,l54⟩ := l53.writeReg (j:=54) e .x15 (key cap) rfl (by decide) rfl ex53
  have r53 : Recorded c (event c.base 53) m53 m54 := h53.recorded rfl
  have src54 : m54.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m54,m53,m52,m51,go_other,advance_other,advance_known,store_other,proceeded,redirected,addr,limit,val,sp]
  let m55 := advanceRegister c.base 54 m54 .x16 (SeenTail.signMask (x))
  have ex54 := SeenTail.RISCV64.execute_srai63 (prepared c.base 54 m54)
    _ (.Regidx 14) (.Regidx 16) _
    (reg14 _ _ ((prepare_read (by decide)).trans src54)) (put16 _ _)
  obtain ⟨h54,l55⟩ := l54.writeReg (j:=55) e .x16 (SeenTail.signMask (x)) rfl (by decide) rfl ex54
  have r54 : Recorded c (event c.base 54) m54 m55 := h54.recorded rfl
  have src55 : m55.regs.get? .x16 = some (SeenTail.signMask x) := by
    simp (disch := decide) only [m55,m54,m53,m52,m51,go_other,advance_other,advance_known,store_other,proceeded,redirected,addr,limit,val,sp]
  let m56 := advanceRegister c.base 55 m55 .x16 ((SeenTail.signMask x) >>> (1 : Nat))
  have ex55 := execute_srli (prepared c.base 55 m55)
    _ (.Regidx 16) (.Regidx 16) _
    (reg16 _ _ ((prepare_read (by decide)).trans src55)) (put16 _ _)
  obtain ⟨h55,l56⟩ := l55.writeReg (j:=56) e .x16 ((SeenTail.signMask x) >>> (1 : Nat)) rfl (by decide) rfl ex55
  have r55 : Recorded c (event c.base 55) m55 m56 := h55.recorded rfl
  have lhs56 : m56.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m56,m55,m54,m53,m52,m51,go_other,advance_other,advance_known,store_other,proceeded,redirected,addr,limit,val,sp]
  have rhs56 : m56.regs.get? .x16 = some (SeenTail.signMask x >>> (1 : Nat)) := by
    simp (disch := decide) only [m56,m55,m54,m53,m52,m51,go_other,advance_other,advance_known,store_other,proceeded,redirected,addr,limit,val,sp]
  let m57 := advanceRegister c.base 56 m56 .x16 (key x)
  have ex56 := HeapFree.RISCV64.execute_xor (prepared c.base 56 m56) _
    (.Regidx 16) (.Regidx 14) (.Regidx 16) _ _
    (reg14 _ _ ((prepare_read (by decide)).trans lhs56)) (reg16 _ _ ((prepare_read (by decide)).trans rhs56)) (put16 _ _)
  obtain ⟨h56,l57⟩ := l56.writeReg (j:=57) e .x16 (key x) rfl (by decide) rfl ex56
  have r56 : Recorded c (event c.base 56) m56 m57 := h56.recorded rfl
  have left : m57.regs.get? .x15 = some (key cap) := by
    simp (disch := decide) only [m57,m56,m55,m54,m53,m52,m51,go_other,advance_other,advance_known,store_other,proceeded,redirected,addr,limit,val,sp]
  have right : m57.regs.get? .x16 = some (key x) := by
    simp (disch := decide) only [m57,m56,m55,m54,m53,m52,m51,go_other,advance_other,advance_known,store_other,proceeded,redirected,addr,limit,val,sp]
  have cond := test57 e l57 left right
  dsimp only at cond
  rw [orderedPath,flipped _ _ hx hc]
  cases test : less cap x
  · rw [if_pos test] at cond
    let u := redirect c.base 57 68 m57
    obtain ⟨h57,l68⟩ := l57.taken (j:=68) e cond
    have r57 : Recorded c (event c.base 57) m57 u := h57.recorded rfl
    simp only [Bool.false_eq_true,if_false,List.append_nil]
    refine ⟨u,r51 (r52 (r53 (r54 (r55 (r56 (r57 (.done _))))))),l68,?_,mem.same rfl,?_,slots.same rfl⟩
    all_goals simp (disch := decide) only [controls,u,m57,m56,m55,m54,m53,m52,m51,go_other,advance_other,advance_known,store_other,proceeded,redirected,addr,limit,val,sp] <;> exact ctl
  rw [if_neg (by rw [test];decide : ¬less cap x = false)] at cond
  let m58 := proceed c.base 57 m57
  obtain ⟨h57,l58⟩ := l57.fall (j:=58) e rfl cond
  have r57 : Recorded c (event c.base 57) m57 m58 := h57.recorded rfl
  have ptr58 : m58.regs.get? .x10 = some (a) := by
    simp (disch := decide) only [m58,m57,m56,m55,m54,m53,m52,m51,go_other,advance_other,advance_known,store_other,proceeded,redirected,addr,limit,val,sp]
  have val58 : m58.regs.get? .x13 = some (cap) := by
    simp (disch := decide) only [m58,m57,m56,m55,m54,m53,m52,m51,go_other,advance_other,advance_known,store_other,proceeded,redirected,addr,limit,val,sp]
  have ok58 : c.writable (a) := (.inr aok)
  let m59 := storeAdvanced p c.base 58 m58 (a) (cap)
  obtain ⟨h58,l59⟩ := l58.store (j:=59) (word:=cap) (ptr:=a) (a:=a) e
    (.Regidx 13) (.Regidx 10) 0 rfl ok58 (alignWrite e ok58) (BitVec.add_zero _)
    (reg10 _ _ ((prepare_read (by decide)).trans ptr58)) (reg13 _ _ ((prepare_read (by decide)).trans val58)) rfl
  have r58 : Recorded c (event c.base 58 (some (a,8))) m58 m59 := by
    apply h58.recorded
    change event c.base 58 ((m58.regs.get? .x10).map (fun x => (x + 0#64,8))) = _
    rw [ptr58]; simp
  obtain ⟨h59,l68⟩ := jump59 e l59
  let u := redirect c.base 59 68 m59
  have r59 : Recorded c (event c.base 59) m59 u := h59.recorded rfl
  have eq : u.mem = (storeWord p t a cap).mem := rfl
  simp only [if_true]
  refine ⟨u,r51 (r52 (r53 (r54 (r55 (r56 (r57 (r58 (r59 (.done _))))))))),l68,?_,(Frame.overwrite mem cap).same eq,?_,
    (Slots.store e slots (.inr (.inr aok)) cap).same eq⟩
  all_goals simp (disch := decide) only [controls,u,m59,m58,m57,m56,m55,m54,m53,m52,m51,go_other,advance_other,advance_known,store_other,proceeded,redirected,addr,limit,val,sp] <;> exact ctl

end Libp2p.ScoreDelivery.RISCV64
