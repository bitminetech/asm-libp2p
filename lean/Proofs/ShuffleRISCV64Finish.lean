import Proofs.ShuffleRISCV64Start

noncomputable section
namespace Libp2p.Shuffle.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort

variable {b : Word} {d r f : Relocation} {s t : CPU} {m a : Machine}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000


variable {v : CPU} {c : Machine}
private theorem aligned_return (addr : Addr) (even : addr.toNat % 2 = 0) : addr &&& ~~~(1 : Addr) = addr := by
  have bit0 : addr &&& (1 : Addr) = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change addr.toNat &&& (2^1-1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact even
  have ones : (1 : Addr) ||| ~~~(1 : Addr) = BitVec.allOnes 64 := by decide
  calc
    addr &&& ~~~(1 : Addr) = (addr &&& (1 : Addr)) ||| (addr &&& ~~~(1 : Addr)) := by
      rw [bit0]
      exact BitVec.zero_or.symm
    _ = addr &&& ((1 : Addr) ||| ~~~(1 : Addr)) := BitVec.and_or_distrib_left.symm
    _ = addr := by rw [ones, BitVec.and_allOnes]



theorem finish (e : Entry b d r f s m) (h : Inv b d r f s m t a) (pc : t.pc = b+74) :
    ∃ v c, Segment b d (buffers b d r f s).fixed 28 t a 32 v c ∧
      v.mem = t.mem ∧ v.reg 10 = 0 ∧ RandomBelow.RISCV64.ABI s v m c := by
  let q := buffers b d r f s
  have code := e.text (t := t) h.stable

  have pc28 := pc
  have board := e.board.of_system h.system
  have view := h.view
  have seg28 : Segment b d q.fixed 28 t a 28 t a := .start
  obtain ⟨a29,f28⟩ := fetch_step (q := q.fixed) (t := t) code (by intro _ _;rfl)
    (board.of_system seg28.system) (seg28.view view) 28 (by decide) pc28 rfl (by intro _ h;cases h)
  obtain ⟨s29,step28⟩ : ∃ v, v = retire d 28 t := ⟨_,rfl⟩
  have seg29 : Segment b d q.fixed 28 t a 29 s29 a29 := by rw [step28]; exact .snoc seg28 f28
  have ef28 := step28.trans (effect28 d t)
  have pc29 : s29.pc = b+76 := by simp [ef28,pc28,BitVec.add_assoc,show t.reg 0#5 = 0#64 from reg_zero t]
  have mem29 : s29.mem = t.mem := by simp [ef28]
  have sp29 : s29.reg 2 = q.sp := by simp [ef28];exact h.sp
  obtain ⟨a30,f29⟩ := fetch_step (q := q.fixed) (t := s29) code (by intro p _;rw [mem29])
    (board.of_system seg29.system) (seg29.view view) 29 (by decide) pc29 (by
      change [Access.read (s29.reg 2+40#64) .double] = _
      rw [sp29];rfl) (by
      intro a ha
      obtain rfl := List.mem_singleton.mp ha
      rw [mem29]
      exact readStack e.valid (h.stable.pass e.access) e.frameRAM 40 (by decide) (by decide))
  obtain ⟨s30,step29⟩ : ∃ v, v = retire d 29 s29 := ⟨_,rfl⟩
  have seg30 : Segment b d q.fixed 28 t a 30 s30 a30 := by rw [step29]; exact .snoc seg29 f29
  have ef29 := step29.trans (effect29 d s29)
  have pc30 : s30.pc = b+78 := by simp [ef29,pc29,BitVec.add_assoc,show t.reg 0#5 = 0#64 from reg_zero t]
  have mem30 : s30.mem = t.mem := by simp [ef29,mem29]
  obtain ⟨a31,f30⟩ := fetch_step (q := q.fixed) (t := s30) code (by intro p _;rw [mem30])
    (board.of_system seg30.system) (seg30.view view) 30 (by decide) pc30 rfl (by intro _ h;cases h)
  obtain ⟨s31,step30⟩ : ∃ v, v = retire d 30 s30 := ⟨_,rfl⟩
  have seg31 : Segment b d q.fixed 28 t a 31 s31 a31 := by rw [step30]; exact .snoc seg30 f30
  have ef30 := step30.trans (effect30 d s30)
  have pc31 : s31.pc = b+80 := by simp [ef30,pc30,BitVec.add_assoc,show t.reg 0#5 = 0#64 from reg_zero t]
  have mem31 : s31.mem = t.mem := by simp [ef30,mem30]
  obtain ⟨a32,f31⟩ := fetch_step (q := q.fixed) (t := s31) code (by intro p _;rw [mem31])
    (board.of_system seg31.system) (seg31.view view) 31 (by decide) pc31 rfl (by intro _ h;cases h)
  obtain ⟨s32,step31⟩ : ∃ v, v = retire d 31 s31 := ⟨_,rfl⟩
  have seg32 : Segment b d q.fixed 28 t a 32 s32 a32 := by rw [step31]; exact .snoc seg31 f31
  have ef31 := step31.trans (effect31 d s31)

  have ra : s30.reg 1 = s.reg 1 := by rw [ef29,reg_put,sp29,mem29,h.link];rfl
  have rv : s31.reg 1 = s.reg 1 := by simpa [ef30] using ra
  have kv : preserved s s31 := by
    rw [ef30,ef29,ef28]
    exact RandomBlock.RISCV64.preservePut _ _ _ _ _ (by decide)
      (RandomBlock.RISCV64.preservePut _ _ _ _ _ (by decide)
        (RandomBlock.RISCV64.preservePut _ _ _ _ _ (by decide) h.nv))
  refine ⟨s32,a32,seg32,?_,?_,?_,?_,?_,?_,h.system.trans seg32.system,seg32.view h.view⟩
  · rw [ef31,branchMem,mem31]
  · simp [ef31,ef30,ef29,ef28];exact reg_zero _
  · rw [ef31]; exact kv
  · rw [ef31,branchReg,ef30,reg_put]
    have hs : s30.reg 2 = q.sp := by simpa [ef29] using sp29
    rw [hs];exact BitVec.sub_add_cancel _ _
  · rw [ef31,branchPC,rv];exact aligned_return _ e.returnAligned
  · rw [ef31,branchReg];exact rv

end Libp2p.Shuffle.RISCV64
