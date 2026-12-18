import Proofs.RandomBelowRISCV64Steps
import Proofs.RandomBelowNumber

noncomputable section
namespace Libp2p.RandomBelow.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort
set_option maxRecDepth 30000
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false

structure Inv (b x n : Word) (s t : CPU) (k : Nat) : Prop where
  pc : t.pc = b + (if k = 0 then 56 else 26)
  mem : t.mem = s.mem
  stack : t.reg 2 = s.reg 2
  ok : t.reg 10 = s.reg 10
  ptr : t.reg 11 = s.reg 11
  bits : t.reg 5 = pending x k
  bound : t.reg 6 = n
  rem : t.reg 7 = residue x n k
  left : t.reg 28 = word k
  nv : preserved s t

variable {b x n : Word} {d : Relocation} {q : Layout} {s t : CPU} {k : Nat}

theorem oneRound (h : Inv b x n s t (k+1)) (count : k < 64) (pos : 0 < n.toNat)
    {m : Machine} (code : Text b d s) (board : ScalarBoard m) (view : StateAgrees m t) :
    ∃ u a, Segment b d q 10 t m 20 u a ∧ Inv b x n s u k := by
  have pc : t.pc = b + 26 := by simpa using h.pc
  have down : word (k+1) - 1#64 = word k := by
    unfold word RandomBlock.word; rw [BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
  have zero : word k = 0#64 ↔ k = 0 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat]
    change k % 2^64 = 0 ↔ _
    omega
  have down' : word (k+1) + 18446744073709551615#64 = word k := by
    change word (k+1) + (-1#64) = _
    rw [← BitVec.sub_eq_add_neg]; exact down
  have mask (a n : Word) :
      a - (((if a.toNat < n.toNat then (1 : Word) else 0) + (-1)) &&& n) = reduce a n := by
    simp only [reduce,BitVec.lt_def]
    split
    · rw [show (1 : Word) + (-1) = 0#64 from rfl,BitVec.zero_and,BitVec.sub_zero]
    · rw [show (0 : Word) + (-1) = BitVec.allOnes 64 from rfl,BitVec.allOnes_and]
  have seg10 : Segment b d q 10 t m 10 t m := .start
  obtain ⟨a11,f10⟩ := fetch_step (q := q) code (t := t) (by intro p _; rw [h.mem])
    (board.of_system seg10.system) (seg10.view view) 10 (by decide) pc rfl (by intro _ h; cases h)
  obtain ⟨s11,step10⟩ : ∃ v, v = retire d 10 t := ⟨_,rfl⟩
  have seg11 : Segment b d q 10 t m 11 s11 a11 := by rw [step10]; exact .snoc seg10 f10
  have e10 := step10.trans (effect10 d t)
  have pc11 : s11.pc = b + 30 := by
    simp [e10,pc,BitVec.add_assoc]
  have mem11 : s11.mem = s.mem := by
    simp [e10,h.mem]
  obtain ⟨a12,f11⟩ := fetch_step (q := q) code (t := s11) (by intro p _; rw [mem11])
    (board.of_system seg11.system) (seg11.view view) 11 (by decide) pc11 rfl (by intro _ h; cases h)
  obtain ⟨s12,step11⟩ : ∃ v, v = retire d 11 s11 := ⟨_,rfl⟩
  have seg12 : Segment b d q 10 t m 12 s12 a12 := by rw [step11]; exact .snoc seg11 f11
  have e11 := step11.trans (effect11 d s11)
  have pc12 : s12.pc = b + 32 := by
    simp [e11,pc11,BitVec.add_assoc]
  have mem12 : s12.mem = s.mem := by
    simp [e11,mem11]
  obtain ⟨a13,f12⟩ := fetch_step (q := q) code (t := s12) (by intro p _; rw [mem12])
    (board.of_system seg12.system) (seg12.view view) 12 (by decide) pc12 rfl (by intro _ h; cases h)
  obtain ⟨s13,step12⟩ : ∃ v, v = retire d 12 s12 := ⟨_,rfl⟩
  have seg13 : Segment b d q 10 t m 13 s13 a13 := by rw [step12]; exact .snoc seg12 f12
  have e12 := step12.trans (effect12 d s12)
  have pc13 : s13.pc = b + 34 := by
    simp [e12,pc12,BitVec.add_assoc]
  have mem13 : s13.mem = s.mem := by
    simp [e12,mem12]
  obtain ⟨a14,f13⟩ := fetch_step (q := q) code (t := s13) (by intro p _; rw [mem13])
    (board.of_system seg13.system) (seg13.view view) 13 (by decide) pc13 rfl (by intro _ h; cases h)
  obtain ⟨s14,step13⟩ : ∃ v, v = retire d 13 s13 := ⟨_,rfl⟩
  have seg14 : Segment b d q 10 t m 14 s14 a14 := by rw [step13]; exact .snoc seg13 f13
  have e13 := step13.trans (effect13 d s13)
  have pc14 : s14.pc = b + 36 := by
    simp [e13,pc13,BitVec.add_assoc]
  have mem14 : s14.mem = s.mem := by
    simp [e13,mem13]
  obtain ⟨a15,f14⟩ := fetch_step (q := q) code (t := s14) (by intro p _; rw [mem14])
    (board.of_system seg14.system) (seg14.view view) 14 (by decide) pc14 rfl (by intro _ h; cases h)
  obtain ⟨s15,step14⟩ : ∃ v, v = retire d 14 s14 := ⟨_,rfl⟩
  have seg15 : Segment b d q 10 t m 15 s15 a15 := by rw [step14]; exact .snoc seg14 f14
  have e14 := step14.trans (effect14 d s14)
  have pc15 : s15.pc = b + 40 := by
    simp [e14,pc14,BitVec.add_assoc]
  have mem15 : s15.mem = s.mem := by
    simp [e14,mem14]
  obtain ⟨a16,f15⟩ := fetch_step (q := q) code (t := s15) (by intro p _; rw [mem15])
    (board.of_system seg15.system) (seg15.view view) 15 (by decide) pc15 rfl (by intro _ h; cases h)
  obtain ⟨s16,step15⟩ : ∃ v, v = retire d 15 s15 := ⟨_,rfl⟩
  have seg16 : Segment b d q 10 t m 16 s16 a16 := by rw [step15]; exact .snoc seg15 f15
  have e15 := step15.trans (effect15 d s15)
  have pc16 : s16.pc = b + 42 := by
    simp [e15,pc15,BitVec.add_assoc]
  have mem16 : s16.mem = s.mem := by
    simp [e15,mem15]
  obtain ⟨a17,f16⟩ := fetch_step (q := q) code (t := s16) (by intro p _; rw [mem16])
    (board.of_system seg16.system) (seg16.view view) 16 (by decide) pc16 rfl (by intro _ h; cases h)
  obtain ⟨s17,step16⟩ : ∃ v, v = retire d 16 s16 := ⟨_,rfl⟩
  have seg17 : Segment b d q 10 t m 17 s17 a17 := by rw [step16]; exact .snoc seg16 f16
  have e16 := step16.trans (effect16 d s16)
  have pc17 : s17.pc = b + 46 := by
    simp [e16,pc16,BitVec.add_assoc]
  have mem17 : s17.mem = s.mem := by
    simp [e16,mem16]
  obtain ⟨a18,f17⟩ := fetch_step (q := q) code (t := s17) (by intro p _; rw [mem17])
    (board.of_system seg17.system) (seg17.view view) 17 (by decide) pc17 rfl (by intro _ h; cases h)
  obtain ⟨s18,step17⟩ : ∃ v, v = retire d 17 s17 := ⟨_,rfl⟩
  have seg18 : Segment b d q 10 t m 18 s18 a18 := by rw [step17]; exact .snoc seg17 f17
  have e17 := step17.trans (effect17 d s17)
  have pc18 : s18.pc = b + 50 := by
    simp [e17,pc17,BitVec.add_assoc]
  have mem18 : s18.mem = s.mem := by
    simp [e17,mem17]
  obtain ⟨a19,f18⟩ := fetch_step (q := q) code (t := s18) (by intro p _; rw [mem18])
    (board.of_system seg18.system) (seg18.view view) 18 (by decide) pc18 rfl (by intro _ h; cases h)
  obtain ⟨s19,step18⟩ : ∃ v, v = retire d 18 s18 := ⟨_,rfl⟩
  have seg19 : Segment b d q 10 t m 19 s19 a19 := by rw [step18]; exact .snoc seg18 f18
  have e18 := step18.trans (effect18 d s18)
  have pc19 : s19.pc = b + 52 := by
    simp [e18,pc18,BitVec.add_assoc]
  have mem19 : s19.mem = s.mem := by
    simp [e18,mem18]
  obtain ⟨a20,f19⟩ := fetch_step (q := q) code (t := s19) (by intro p _; rw [mem19])
    (board.of_system seg19.system) (seg19.view view) 19 (by decide) pc19 rfl (by intro _ h; cases h)
  obtain ⟨s20,step19⟩ : ∃ v, v = retire d 19 s19 := ⟨_,rfl⟩
  have seg20 : Segment b d q 10 t m 20 s20 a20 := by rw [step19]; exact .snoc seg19 f19
  have e19 := step19.trans (effect19 d s19)
  refine ⟨s20,a20,seg20,?_⟩
  have twice := pending_next x count
  have res := reduce_next x n pos count
  unfold incoming at res
  rw [BitVec.add_assoc] at res
  have stack : t.reg 2#5 = s.reg 2#5 := h.stack
  have ok : t.reg 10#5 = s.reg 10#5 := h.ok
  have ptr : t.reg 11#5 = s.reg 11#5 := h.ptr
  have bits : t.reg 5#5 = pending x (k+1) := h.bits
  have bound : t.reg 6#5 = n := h.bound
  have rem : t.reg 7#5 = residue x n (k+1) := h.rem
  have left : t.reg 28#5 = word (k+1) := h.left
  have mask' := mask (residue x n (k+1) + (residue x n (k+1) + (pending x (k+1) >>> 63))) n
  have reduced := mask'.trans res
  simp [BitVec.add_assoc] at reduced
  by_cases lastBit : k = 0
  · have hb := eq_true lastBit
    constructor <;>
      simp [e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,pc,h.mem,h.stack,h.ok,h.ptr,h.bits,h.bound,h.left,h.rem,h.nv,down,zero,twice,res,BitVec.add_assoc,Branch.taken,down',stack,bits,bound,rem,left,reduced,ptr,ok,hb]
    all_goals
      refine ⟨Eq.trans ?_ h.nv.1,?_⟩
      · simp [savedRegisters]
      · intro r hr
        refine Eq.trans ?_ (h.nv.2 _ hr)
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  · have hb := eq_false lastBit
    constructor <;>
      simp [e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,pc,h.mem,h.stack,h.ok,h.ptr,h.bits,h.bound,h.left,h.rem,h.nv,down,zero,twice,res,BitVec.add_assoc,Branch.taken,down',stack,bits,bound,rem,left,reduced,ptr,ok,hb]
    all_goals
      refine ⟨Eq.trans ?_ h.nv.1,?_⟩
      · simp [savedRegisters]
      · intro r hr
        refine Eq.trans ?_ (h.nv.2 _ hr)
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> simp

end Libp2p.RandomBelow.RISCV64
