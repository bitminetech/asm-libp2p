import Proofs.ShuffleStack
import Proofs.ShuffleRISCV64Swap

noncomputable section
namespace Libp2p.Shuffle.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort

variable {b : Word} {d r f : Relocation} {s t : CPU} {m a : Machine}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000

variable {q : Layout}

theorem Segment.append {i j k : Nat} {p : Plan} {v : CPU} {n : Machine}
    (xs : Segment b d p i s m j t a) (ys : Segment b d p j t a k v n) :
    Segment b d p i s m k v n := by
  induction ys with
  | start => exact xs
  | snoc _ f ih => exact .snoc ih f


theorem writeStack (g : q.Valid) (acc : q.Access t.mem) (area : RAMWindow q.sp 48)
    (k : Nat) (hk : k+8 ≤ 48) (even : k % 8 = 0) :
    RandomBlock.RISCV64.Allowed t (.write (q.sp+word k) .double) := by
  have pair := accessAt area g.inner.aligned k hk even
  exact ⟨pair,(Bool.and_eq_true _ _).mpr ⟨beq_iff_eq.mpr pair.2,acc.store g k hk⟩⟩

theorem outerText (g : q.Valid) (h : Delta q.Scratch t.mem s.mem)
    (text : q.wrapper = ⟨b,84⟩) : TextFrame b t s := by
  have x := h.scratch.outer g
  rw [text] at x;exact x

theorem prepare (pc10 : t.pc = b+26) (board : ScalarBoard m) (view : StateAgrees m t)
    (code : Text b d t)
    (g : q.Valid) (acc : q.Access t.mem) (area : RAMWindow q.sp 48) (text : q.wrapper = ⟨b,84⟩)

    (sp10 : t.reg 2 = q.sp) :
    ∃ v a, Segment b d q.fixed 10 t m 13 v a ∧
      v.pc = b+32 ∧
      v.mem = prep q t.mem (t.reg 6) ∧
      v.reg 2 = q.sp ∧ preserved t v := by
  have seg10 : Segment b d q.fixed 10 t m 10 t m := .start
  obtain ⟨a11,f10⟩ := fetch_step (q := q.fixed) (t := t) code (by intro _ _;rfl)
    (board.of_system seg10.system) (seg10.view view) 10 (by decide) pc10 (by
      change [Access.write (t.reg 2+0#64) .double] = _
      rw [sp10,BitVec.add_zero];rfl) (by
      intro a ha
      obtain rfl := List.mem_singleton.mp ha
      simpa [word] using writeStack g acc area 0 (by decide) (by decide))
  obtain ⟨s11,step10⟩ : ∃ v, v = retire d 10 t := ⟨_,rfl⟩
  have seg11 : Segment b d q.fixed 10 t m 11 s11 a11 := by rw [step10]; exact .snoc seg10 f10
  have ef10 := step10.trans (effect10 d t)
  have pc11 : s11.pc = b+28 := by simp [ef10,pc10,BitVec.add_assoc,show t.reg 0#5 = 0#64 from reg_zero t]
  have sp11 : s11.reg 2 = q.sp := by simp [ef10,show t.reg 0#5 = 0#64 from reg_zero t];exact sp10
  have mem11 : s11.mem = t.mem.write64 q.sp (t.reg 6) := by
    rw [ef10,memory_write,sp10,show q.sp + 0 = q.sp from BitVec.add_zero _]
  have ch11 : Delta q.Scratch t.mem s11.mem := by
    rw [mem11]
    exact (Delta.refl _ _).store _ _ g.inner.slot (fun _ h => .inl (g.slot h))
  obtain ⟨a12,f11⟩ := fetch_step (q := q.fixed) (t := s11) code (outerText g ch11 text)
    (board.of_system seg11.system) (seg11.view view) 11 (by decide) pc11 rfl (by intro _ h;cases h)
  obtain ⟨s12,step11⟩ : ∃ v, v = retire d 11 s11 := ⟨_,rfl⟩
  have seg12 : Segment b d q.fixed 10 t m 12 s12 a12 := by rw [step11]; exact .snoc seg11 f11
  have ef11 := step11.trans (effect11 d s11)
  have pc12 : s12.pc = b+30 := by simp [ef11,pc11,BitVec.add_assoc,show t.reg 0#5 = 0#64 from reg_zero t]
  have sp12 : s12.reg 2 = q.sp := by simp [ef11,show t.reg 0#5 = 0#64 from reg_zero t];exact sp11
  have mem12 : s12.mem = s11.mem := by simp [ef11,show t.reg 0#5 = 0#64 from reg_zero t]
  have ch12 : Delta q.Scratch t.mem s12.mem := by rw [mem12];exact ch11
  have rem : s12.reg 6 = t.reg 6 - 1 := by
    simp [ef11,ef10,BitVec.sub_eq_add_neg]
  obtain ⟨a13,f12⟩ := fetch_step (q := q.fixed) (t := s12) code (outerText g ch12 text)
    (board.of_system seg12.system) (seg12.view view) 12 (by decide) pc12 (by
      change [Access.write (s12.reg 2+24#64) .double] = _
      rw [sp12];rfl) (by
      intro a ha
      obtain rfl := List.mem_singleton.mp ha
      exact (writeStack g (t := s12) (ch12.pass acc) area 24 (by decide) (by decide)))
  obtain ⟨s13,step12⟩ : ∃ v, v = retire d 12 s12 := ⟨_,rfl⟩
  have seg13 : Segment b d q.fixed 10 t m 13 s13 a13 := by rw [step12]; exact .snoc seg12 f12
  have ef12 := step12.trans (effect12 d s12)
  have pc13 : s13.pc = b+32 := by simp [ef12,pc12,BitVec.add_assoc,show t.reg 0#5 = 0#64 from reg_zero t]
  have sp13 : s13.reg 2 = q.sp := by simp [ef12,show t.reg 0#5 = 0#64 from reg_zero t];exact sp12
  have store : s13.mem = s12.mem.write64 (q.sp+24) (t.reg 6-1) := by
    rw [ef12,memory_write,sp12,rem]
  have mem13 : s13.mem = prep q t.mem (t.reg 6) := by rw [store,mem12,mem11];rfl
  refine ⟨s13,a13,seg13,pc13,mem13,?_,?_⟩
  · exact sp13
  · have regs (i : Reg) : s13.reg i = s12.reg i := by rw [ef12,reg_write,reg_advance]
    have reg (i : Reg) : s11.reg i = t.reg i := by rw [ef10,reg_write,reg_advance]
    constructor
    · simp [savedRegisters,regs,ef11,reg]
    · intro idx hg
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with h|h|h|h|h|h <;> subst idx <;> simp [regs,ef11,reg]

end Libp2p.Shuffle.RISCV64
