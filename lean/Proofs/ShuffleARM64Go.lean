import Proofs.ShuffleARM64Prepare

namespace Libp2p.Shuffle.ARM64
open Arm64 Crypto.ARM64.Imported

variable {b : Word} {d r f : Relocation} {s t : State}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000

variable {q : Layout}

theorem go (pc13 : t.pc = b+52) (live13 : t.status = .Running)
    (code : loaded b d t.mem)
    (g : q.Valid) (acc : q.Access t.mem) (aligned : t.spAligned = true)
    (sp13 : t.sp = q.sp) (slots : Slots q t.mem) :
    ∃ v, Segment b d q.fixed 13 t 16 v ∧
      v.pc = draw b d ∧ v.status = .Running ∧ v.sp = q.sp ∧
      v.readReg64 .x0 = q.drbg ∧ v.readReg64 .x1 = q.sp ∧
      v.readReg64 .lr = b+64 ∧
      v.mem = t.mem ∧ kept t v := by
  have seg13 : Segment b d q.fixed 13 t 13 t := .start
  have f13 : Fetched b d q.fixed 13 t := fetch_step 13 (by decide) pc13 live13 code (by
      change [DataAccess.mk false (t.sp+8) 8] = _
      rw [sp13];rfl)
  obtain ⟨s14,step13⟩ : ∃ v, v = retire d 13 t := ⟨_,rfl⟩
  have seg14 : Segment b d q.fixed 13 t 14 s14 := by rw [step13]; exact .snoc seg13 f13
  have ef13 := step13.trans (effect13 d t aligned (by rw [sp13];exact acc.load g 8 (by decide)))
  have pc14 : s14.pc = b+56 := by simp [ef13,pc13,BitVec.add_assoc,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6]
  have live14 : s14.status = .Running := by simp [ef13,live13,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6]
  have mem14 : s14.mem = t.mem := by simp [ef13,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6]
  have f14 : Fetched b d q.fixed 14 s14 := fetch_step 14 (by decide) pc14 live14 (by rw [mem14]; exact code) rfl
  obtain ⟨s15,step14⟩ : ∃ v, v = retire d 14 s14 := ⟨_,rfl⟩
  have seg15 : Segment b d q.fixed 13 t 15 s15 := by rw [step14]; exact .snoc seg14 f14
  have ef14 := step14.trans (effect14 d s14 )
  have pc15 : s15.pc = b+60 := by simp [ef14,pc14,BitVec.add_assoc,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6]
  have live15 : s15.status = .Running := by simp [ef14,live14,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6]
  have mem15 : s15.mem = t.mem := by simp [ef14,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,mem14]
  have f15 : Fetched b d q.fixed 15 s15 := fetch_step 15 (by decide) pc15 live15 (by rw [mem15]; exact code) rfl
  obtain ⟨s16,step15⟩ : ∃ v, v = retire d 15 s15 := ⟨_,rfl⟩
  have seg16 : Segment b d q.fixed 13 t 16 s16 := by rw [step15]; exact .snoc seg15 f15
  have ef15 := step15.trans (effect15 d s15 )
  refine ⟨s16,seg16,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [ef15,ef14,ef13,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,pc13,BitVec.add_assoc,sp13,show t.sp = q.sp from sp13,draw,live13] <;> rfl
  · simp [ef15,ef14,ef13,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,pc13,BitVec.add_assoc,sp13,show t.sp = q.sp from sp13,draw,live13] <;> rfl
  · simp [ef15,ef14,ef13,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,pc13,BitVec.add_assoc,sp13,show t.sp = q.sp from sp13,draw,live13] <;> rfl
  · simp [ef15,ef14,ef13,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,pc13,BitVec.add_assoc,sp13,show t.sp = q.sp from sp13,draw,live13] <;> exact slots.drbg
  · simp [ef15,ef14,ef13,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,pc13,BitVec.add_assoc,sp13,show t.sp = q.sp from sp13,draw,live13] <;> rfl
  · simp [ef15,ef14,ef13,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,pc13,BitVec.add_assoc,sp13,show t.sp = q.sp from sp13,draw,live13] <;> rfl
  · simp [ef15,ef14,ef13,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,pc13,BitVec.add_assoc,sp13,show t.sp = q.sp from sp13,draw,live13] <;> rfl
  · simp only [ef15,ef14,ef13]
    exact ⟨rfl,by intro j; interval_cases j <;> rfl⟩

end Libp2p.Shuffle.ARM64
