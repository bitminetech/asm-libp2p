import Proofs.ShuffleARM64Loop

namespace Libp2p.Shuffle.ARM64
open Arm64 Crypto.ARM64.Imported

variable {b : Word} {d r f : Relocation} {s t : State}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000


variable {v : State}

theorem reserve (e : Entry b d r f s) :
    let q := buffers b d r f s
    ∃ u, Segment b d q.fixed 0 s 3 u ∧
      u.pc = b+12 ∧ u.status = .Running ∧ u.sp = q.sp ∧
      u.readReg64 .x0 = q.dataPtr ∧ u.readReg64 .x1 = q.rangePtr ∧ u.readReg64 .x2 = q.drbg ∧
      Delta q.Scratch s.mem u.mem ∧ kept s u ∧
      u.mem.read64 (q.sp+40) = s.readReg64 .lr ∧ u.mem.read64 (q.sp+32) = s.readReg64 .x29 := by
  intro q
  have g : q.Valid := e.valid
  have pc0 : s.pc = b+word 0 := by simpa [word,RandomBlock.word] using e.pc
  have base : s.sp + 18446744073709551600#64 = q.sp + 32 := by
    change _ = s.sp - 48 + 32
    rw [BitVec.sub_eq_add_neg,BitVec.add_assoc];rfl
  have next : s.sp + 18446744073709551600#64 + 8#64 = q.sp + 40 := by
    rw [base,BitVec.add_assoc];rfl
  have live0 := e.running
  have code := e.code
  have seg0 : Segment b d q.fixed 0 s 0 s := .start
  have f0 : Fetched b d q.fixed 0 s := fetch_step 0 (by decide) pc0 live0 code (by change pair true (s.sp + 18446744073709551600#64) = pair true (q.sp+32);rw [base])
  obtain ⟨s1,step0⟩ : ∃ v, v = retire d 0 s := ⟨_,rfl⟩
  have seg1 : Segment b d q.fixed 0 s 1 s1 := by rw [step0]; exact .snoc seg0 f0
  have ef0 := step0.trans (effect0 d s ((RandomBlock.ARM64.sp_alignment s).mpr e.aligned)
    (by rw [base];exact e.access.store g 32 (by decide))
    (by rw [next];exact e.access.store g 40 (by decide)))

  have mem1 : s1.mem = (s.mem.write64 (q.sp+32) (s.readReg64 .x29)).write64
      (q.sp+40) (s.readReg64 .lr) := by
    simp only [ef0,mem_advance,RandomBelow.ARM64.regMem,mem_set_mem,next,base,BitVec.add_assoc];rfl
  have saved : Delta q.Scratch s.mem s1.mem := by
    rw [mem1]
    exact ((Delta.refl _ _).push g 32 (by decide) _).push g 40 (by decide) _
  have code1 := e.text (t := s1) saved.scratch
  have pc1 : s1.pc = b+4 := by simp [ef0,e.pc,BitVec.add_assoc,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6]
  have live1 : s1.status = .Running := by simp [ef0,live0,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6]
  have f1 : Fetched b d q.fixed 1 s1 := fetch_step 1 (by decide) pc1 live1 code1 rfl
  obtain ⟨s2,step1⟩ : ∃ v, v = retire d 1 s1 := ⟨_,rfl⟩
  have seg2 : Segment b d q.fixed 0 s 2 s2 := by rw [step1]; exact .snoc seg1 f1
  have ef1 := step1.trans (effect1 d s1 )
  have pc2 : s2.pc = b+8 := by simp [ef1,pc1,BitVec.add_assoc,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6]
  have live2 : s2.status = .Running := by simp [ef1,live1,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6]
  have f2 : Fetched b d q.fixed 2 s2 := fetch_step 2 (by decide) pc2 live2 (by rw [ef1];exact code1) rfl
  obtain ⟨s3,step2⟩ : ∃ v, v = retire d 2 s2 := ⟨_,rfl⟩
  have seg3 : Segment b d q.fixed 0 s 3 s3 := by rw [step2]; exact .snoc seg2 f2
  have ef2 := step2.trans (effect2 d s2 )
  have pc3 : s3.pc = b+12 := by simp [ef2,pc2,BitVec.add_assoc,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6]
  have live3 : s3.status = .Running := by simp [ef2,live2,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6]

  have mem3 : s3.mem = s1.mem := by rw [ef2,ef1];rfl
  refine ⟨s3,seg3,pc3,live3,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change s3.sp = s.sp - 48
    simp [ef2,ef1,ef0,Reg.x29,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rw [ef2,ef1,ef0];rfl
  · rw [ef2,ef1,ef0];rfl
  · rw [ef2,ef1,ef0];rfl
  · rw [mem3];exact saved
  · rw [ef2,ef1,ef0]
    constructor
    · simp [Reg.x29]
    · intro j;interval_cases j <;> rfl
  · rw [mem3,mem1];exact RandomBlock.store_load _ _ _
  · rw [mem3,mem1]
    exact (laneOther _ _ _ 5 4 (by decide) (by decide) (by decide)).trans (RandomBlock.store_load _ _ _)

end Libp2p.Shuffle.ARM64
