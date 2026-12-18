import Proofs.RandomBelowRISCV64Grants
import Proofs.RandomBelowFrame

noncomputable section
namespace Libp2p.RandomBelow.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort

variable {b : Word} {d r : Relocation} {s t : CPU} {m a : Machine}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000

open MplexHeader.RISCV64 (jumpOffset)
set_option linter.unusedSimpArgs false

theorem Entry.text (e : Entry b d r s m) : Text b d s :=
  ⟨e.valid.wrapper,e.code,e.wrapperAligned,e.wrapperRAM,e.wrapperExec,by have := e.drawAligned; omega⟩

theorem Entry.localAligned (e : Entry b d r s m) : (buffers b d r s).pack.toNat % 8 = 0 := by
  change (s.reg 2 - 48).toNat % 8 = 0
  rw [BitVec.toNat_sub,show (48 : Word).toNat = 48 from rfl]
  have := e.aligned
  have := e.available
  omega

theorem localWrite (e : Entry b d r s m) (st : Prepared (buffers b d r s) s.mem t.mem)
    (k : Nat) (fit : k+8 ≤ 48) (eight : k % 8 = 0) :
    RandomBlock.RISCV64.Allowed t (.write ((buffers b d r s).pack + word k) .double) := by
  have h := accessAt e.localRAM e.localAligned k fit eight
  exact ⟨h,(Bool.and_eq_true _ _).mpr ⟨beq_iff_eq.mpr h.2,st.localWrite e.valid e.access k fit⟩⟩

theorem effect0 (d : Relocation) (s : CPU) : retire d 0 s = (s.advance 2).put 2 (s.reg 2 + (-48)) := rfl

theorem effect1 (d : Relocation) (s : CPU) : retire d 1 s = (s.advance 2).write (s.mem.write64 (s.reg 2+40) (s.reg 1)) := rfl

theorem effect2 (d : Relocation) (s : CPU) : retire d 2 s = (s.advance 2).write (s.mem.write64 (s.reg 2+32) (s.reg 11)) := rfl

theorem effect3 (d : Relocation) (s : CPU) : retire d 3 s = (s.advance 2).put 11 (s.reg 0 + s.reg 2) := rfl

theorem effect4 (d : Relocation) (s : CPU) :
    retire d 4 s = branchTo (s.put 1 (s.pc+4)) (s.pc+(jumpOffset d).signExtend 64) := rfl

structure Begun (b : Word) (d r : Relocation) (s : CPU) (m : Machine) (u : CPU) (n : Machine) : Prop where
  run : Segment b d (buffers b d r s) 0 s m 3 u n
  pc : u.pc = b + 6
  sp : u.reg 2 = (buffers b d r s).pack
  st : Prepared (buffers b d r s) s.mem u.mem
  mem : u.mem = (s.mem.write64 ((buffers b d r s).pack+40) (s.reg 1)).write64
    ((buffers b d r s).pack+32) (s.reg 11)
  drbg : u.reg 10 = s.reg 10
  kept : preserved s u

theorem reserve (e : Entry b d r s m) :
    let q := buffers b d r s
    ∃ s1 a1, Segment b d q 0 s m 1 s1 a1 ∧ s1.pc = b+2 ∧ s1.reg 2 = q.pack ∧
      Prepared q s.mem s1.mem ∧ s1 = (s.advance 2).put 2 (s.reg 2 + (-48)) := by
  intro q
  have seg0 : Segment b d q 0 s m 0 s m := .start
  have pc0 : s.pc = b+word 0 := by simpa [word,RandomBlock.word] using e.pc
  have st0 := Prepared.refl q s.mem
  obtain ⟨a1,f0⟩ := fetch_step (q := q) (t := s) e.text (st0.text e.valid)
    (e.board.of_system seg0.system) (seg0.view e.view) 0 (by decide) pc0 rfl (by intro _ h; cases h)
  obtain ⟨s1,step0⟩ : ∃ v, v = retire d 0 s := ⟨_,rfl⟩
  have seg1 : Segment b d q 0 s m 1 s1 a1 := by rw [step0]; exact .snoc seg0 f0
  have ef0 := step0.trans (effect0 d s)
  have pc1 : s1.pc = b+2 := by simp [ef0,e.pc,BitVec.add_assoc]
  have sp1 : s1.reg 2 = q.pack := by simp [ef0,q,Layout.pack,buffers,BitVec.sub_eq_add_neg]
  have st1 : Prepared q s.mem s1.mem := by
    simp only [ef0,memory_write,memory_put,memory_advance]
    exact st0
  exact ⟨s1,a1,seg1,pc1,sp1,st1,ef0⟩

theorem storeRA (e : Entry b d r s m) {s1 : CPU} {a1 : Machine}
    (seg1 : Segment b d (buffers b d r s) 0 s m 1 s1 a1) (pc1 : s1.pc = b+2)
    (sp1 : s1.reg 2 = (buffers b d r s).pack)
    (st1 : Prepared (buffers b d r s) s.mem s1.mem) :
    let q := buffers b d r s
    ∃ s2 a2, Segment b d q 0 s m 2 s2 a2 ∧ s2.pc = b+4 ∧ s2.reg 2 = q.pack ∧
      Prepared q s.mem s2.mem ∧ s2 = (s1.advance 2).write (s1.mem.write64 (s1.reg 2+40) (s1.reg 1)) := by
  intro q
  obtain ⟨a2,f1⟩ := fetch_step (q := q) (t := s1) e.text (st1.text e.valid)
    (e.board.of_system seg1.system) (seg1.view e.view) 1 (by decide) pc1 (by
      change [Access.write (s1.reg 2+40) .double] = _
      rw [sp1]; rfl) (by
      intro acc ha
      obtain rfl := List.mem_singleton.mp ha
      exact localWrite (t := s1) e st1 40 (by decide) (by decide))
  obtain ⟨s2,step1⟩ : ∃ v, v = retire d 1 s1 := ⟨_,rfl⟩
  have seg2 : Segment b d q 0 s m 2 s2 a2 := by rw [step1]; exact .snoc seg1 f1
  have ef1 := step1.trans (effect1 d s1)
  have pc2 : s2.pc = b+4 := by simp [ef1,pc1,BitVec.add_assoc]
  have sp2 : s2.reg 2 = q.pack := by simpa [ef1] using sp1
  have st2 : Prepared q s.mem s2.mem := by
    simp only [ef1,memory_write,memory_put,memory_advance,sp1]
    exact st1.push e.valid 40 _ (by decide : 40+8 ≤ 48)
  exact ⟨s2,a2,seg2,pc2,sp2,st2,ef1⟩

theorem storeSel (e : Entry b d r s m) {s2 : CPU} {a2 : Machine}
    (seg2 : Segment b d (buffers b d r s) 0 s m 2 s2 a2) (pc2 : s2.pc = b+4)
    (sp2 : s2.reg 2 = (buffers b d r s).pack)
    (st2 : Prepared (buffers b d r s) s.mem s2.mem) :
    let q := buffers b d r s
    ∃ s3 a3, Segment b d q 0 s m 3 s3 a3 ∧ s3.pc = b+6 ∧ s3.reg 2 = q.pack ∧
      Prepared q s.mem s3.mem ∧ s3 = (s2.advance 2).write (s2.mem.write64 (s2.reg 2+32) (s2.reg 11)) := by
  intro q
  obtain ⟨a3,f2⟩ := fetch_step (q := q) (t := s2) e.text (st2.text e.valid)
    (e.board.of_system seg2.system) (seg2.view e.view) 2 (by decide) pc2 (by
      change [Access.write (s2.reg 2+32) .double] = _
      rw [sp2]; rfl) (by
      intro acc ha
      obtain rfl := List.mem_singleton.mp ha
      exact localWrite (t := s2) e st2 32 (by decide) (by decide))
  obtain ⟨s3,step2⟩ : ∃ v, v = retire d 2 s2 := ⟨_,rfl⟩
  have seg3 : Segment b d q 0 s m 3 s3 a3 := by rw [step2]; exact .snoc seg2 f2
  have ef2 := step2.trans (effect2 d s2)
  have pc3 : s3.pc = b+6 := by simp [ef2,pc2,BitVec.add_assoc]
  have sp3 : s3.reg 2 = q.pack := by simpa [ef2] using sp2
  have st3 : Prepared q s.mem s3.mem := by
    simp only [ef2,memory_write,memory_put,memory_advance,sp2]
    exact st2.push e.valid 32 _ (by decide : 32+8 ≤ 48)
  exact ⟨s3,a3,seg3,pc3,sp3,st3,ef2⟩

theorem beginDraw (e : Entry b d r s m) : ∃ u n, Begun b d r s m u n := by
  let q := buffers b d r s
  obtain ⟨s1,a1,seg1,pc1,sp1,st1,ef0⟩ := reserve e
  obtain ⟨s2,a2,seg2,pc2,sp2,st2,ef1⟩ := storeRA e seg1 pc1 sp1 st1
  obtain ⟨s3,a3,seg3,pc3,sp3,st3,ef2⟩ := storeSel e seg2 pc2 sp2 st2
  have m1 : s1.mem = s.mem := by rw [ef0,memory_put,memory_advance]
  have link : s1.reg 1 = s.reg 1 := by simp [ef0]
  have inp : s2.reg 11 = s.reg 11 := by simp [ef1,ef0]
  have m2 : s2.mem = s.mem.write64 (q.pack+40) (s.reg 1) := by
    rw [ef1,memory_write,m1,sp1,link]
  have m3 : s3.mem = (s.mem.write64 (q.pack+40) (s.reg 1)).write64 (q.pack+32) (s.reg 11) := by
    rw [ef2,memory_write,m2,sp2,inp]
  have reg (i : Reg) : s3.reg i = s1.reg i := by
    rw [ef2,reg_write,reg_advance,ef1,reg_write,reg_advance]
  have k1 : preserved s s1 := by
    rw [ef0]
    exact RandomBlock.RISCV64.preservePut s s 2 2 (s.reg 2+(-48)) (by decide) ⟨rfl,fun _ _ => rfl⟩
  refine ⟨s3,a3,seg3,pc3,sp3,st3,m3,?_,?_,fun i hi => (reg i).trans (k1.2 _ hi)⟩
  · rw [reg];simp [ef0]
  · refine Eq.trans ?_ k1.1
    simp only [savedRegisters,reg]

theorem reach (e : Entry b d r s m) :
    ∃ u a, Segment b d (buffers b d r s) 0 s m 5 u a ∧ Ready b d r s u ∧ preserved s u ∧
      u.mem.read64 ((buffers b d r s).pack+32) = s.reg 11 ∧
      u.mem.read64 ((buffers b d r s).pack+40) = s.reg 1 := by
  let q := buffers b d r s
  obtain ⟨s3,a3,h⟩ := beginDraw e
  have seg3 := h.run
  have sp3 := h.sp
  have st3 := h.st
  have pc3 := h.pc
  obtain ⟨a4,f3⟩ := fetch_step (q := q) (t := s3) e.text (st3.text e.valid)
    (e.board.of_system seg3.system) (seg3.view e.view) 3 (by decide) pc3 rfl (by intro _ h; cases h)
  obtain ⟨s4,step3⟩ : ∃ v, v = retire d 3 s3 := ⟨_,rfl⟩
  have seg4 : Segment b d q 0 s m 4 s4 a4 := by rw [step3]; exact .snoc seg3 f3
  have ef3 := step3.trans (effect3 d s3)
  have pc4 : s4.pc = b+8 := by simp [ef3,pc3,BitVec.add_assoc]
  have sp4 : s4.reg 2 = q.pack := by simpa [ef3] using sp3
  have st4 : Prepared q s.mem s4.mem := by
    simp only [ef3,memory_write,memory_put,memory_advance,sp3]
    exact st3
  obtain ⟨a5,f4⟩ := fetch_step (q := q) (t := s4) e.text (st4.text e.valid)
    (e.board.of_system seg4.system) (seg4.view e.view) 4 (by decide) pc4 rfl (by intro _ h; cases h)
  obtain ⟨s5,step4⟩ : ∃ v, v = retire d 4 s4 := ⟨_,rfl⟩
  have seg5 : Segment b d q 0 s m 5 s5 a5 := by rw [step4]; exact .snoc seg4 f4
  have ef4 := step4.trans (effect4 d s4)
  have reg (i : Reg) : s5.reg i = (s4.put 1 (s4.pc+4)).reg i := by rw [ef4];rfl
  have mem : s5.mem = s4.mem := by rw [ef4];rfl
  have saves : s4.mem = (s.mem.write64 (q.pack+40) (s.reg 1)).write64 (q.pack+32) (s.reg 11) := by
    rw [ef3,memory_put,memory_advance]; exact h.mem
  refine ⟨s5,a5,seg5,⟨?_,?_,?_,?_,?_,by rw [mem];exact st4⟩,?_,?_,?_⟩
  · rw [ef4];exact congrArg (· + (jumpOffset d).signExtend 64) pc4
  · rw [reg]; simpa using sp4
  · rw [reg]; simpa [ef3] using h.drbg
  · rw [reg]; simp [ef3]; change s3.reg 0 + s3.reg 2 = _;rw [reg_zero];exact (BitVec.zero_add _).trans sp3
  · rw [reg,reg_put,pc4,BitVec.add_assoc];rfl
  · rw [ef4];change preserved s ((s4.advance 4).put 1 (s4.pc+4))
    constructor
    · exact Eq.trans (by simp [ef3,savedRegisters]) h.kept.1
    · intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      refine Eq.trans ?_ (h.kept.2 x (by simpa using hx))
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [ef3]
  · rw [mem,saves]; exact RandomBlock.store_load _ _ _
  · rw [mem,saves]
    exact (laneAfter _ _ _ 4 5 (by decide) (by decide)).trans (RandomBlock.store_load _ _ _)

end Libp2p.RandomBelow.RISCV64
