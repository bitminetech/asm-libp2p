import Proofs.ShuffleARM64Reserve

namespace Libp2p.Shuffle.ARM64
open Arm64 Crypto.ARM64.Imported

variable {b : Word} {d r f : Relocation} {s t : State}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000

variable {q : Layout}

theorem initializeStack (pc3 : t.pc = b+12) (live3 : t.status = .Running)
    (code : loaded b d t.mem)
    (g : q.Valid) (acc : q.Access t.mem) (aligned : t.spAligned = true)
    (loaded : ∀ v : State, Delta q.Scratch t.mem v.mem → loaded b d v.mem)
    (sp3 : t.sp = q.sp) (data : t.readReg64 .x0 = q.dataPtr)
    (ptr3 : t.readReg64 .x1 = q.rangePtr) (drbg : t.readReg64 .x2 = q.drbg)
    (first : t.mem.read64 q.rangePtr = word q.first)
    (count : t.mem.read64 (q.rangePtr+8#64) = word q.count) :
    ∃ v, Segment b d q.fixed 3 t 8 v ∧
      v.status = .Running ∧ v.pc = b+32 ∧
      v.mem = setup q t.mem ∧
      v.sp = q.sp ∧ v.readReg64 .x4 = word q.count ∧ kept t v := by
  have seg3 : Segment b d q.fixed 3 t 3 t := .start
  have f3 : Fetched b d q.fixed 3 t := fetch_step 3 (by decide) pc3 live3 code (by
      change [DataAccess.mk false (t.readReg64 .x1+0) 8] = _
      rw [ptr3,show ∀ x : Word, x + 0 = x from fun _ => BitVec.add_zero _];rfl)
  obtain ⟨s4,step3⟩ : ∃ v, v = retire d 3 t := ⟨_,rfl⟩
  have seg4 : Segment b d q.fixed 3 t 4 s4 := by rw [step3]; exact .snoc seg3 f3
  have ef3 := step3.trans (effect3 d t (by rw [ptr3];simpa [word] using acc.arg g 0 (by decide)))
  have pc4 : s4.pc = b+16 := by simp [ef3,pc3,BitVec.add_assoc,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6]
  have live4 : s4.status = .Running := by simp [ef3,live3,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6]
  have sp4 : s4.sp = q.sp := by simp [ef3,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6];exact sp3
  have ptr4 : s4.readReg64 .x1 = q.rangePtr := by simp [ef3,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6];exact ptr3
  have mem4 : s4.mem = t.mem := by simp [ef3,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6]
  have f4 : Fetched b d q.fixed 4 s4 := fetch_step 4 (by decide) pc4 live4 (by rw [mem4]; exact code) (by
      change [DataAccess.mk false (s4.readReg64 .x1+8) 8] = _
      rw [ptr4];rfl)
  obtain ⟨s5,step4⟩ : ∃ v, v = retire d 4 s4 := ⟨_,rfl⟩
  have seg5 : Segment b d q.fixed 3 t 5 s5 := by rw [step4]; exact .snoc seg4 f4
  have ef4 := step4.trans (effect4 d s4 (by rw [ptr4,mem4];exact acc.arg g 8 (by decide)))
  have pc5 : s5.pc = b+20 := by simp [ef4,pc4,BitVec.add_assoc,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6]
  have live5 : s5.status = .Running := by simp [ef4,live4,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6]
  have sp5 : s5.sp = q.sp := by simp [ef4,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6];exact sp4
  have mem5 : s5.mem = t.mem := by simp [ef4,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,mem4]
  have f5 : Fetched b d q.fixed 5 s5 := fetch_step 5 (by decide) pc5 live5 (by rw [mem5]; exact code) rfl
  obtain ⟨s6,step5⟩ : ∃ v, v = retire d 5 s5 := ⟨_,rfl⟩
  have seg6 : Segment b d q.fixed 3 t 6 s6 := by rw [step5]; exact .snoc seg5 f5
  have ef5 := step5.trans (effect5 d s5 )
  have pc6 : s6.pc = b+24 := by simp [ef5,pc5,BitVec.add_assoc,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6]
  have live6 : s6.status = .Running := by simp [ef5,live5,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6]
  have sp6 : s6.sp = q.sp := by simp [ef5,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6];exact sp5
  have mem6 : s6.mem = t.mem := by simp [ef5,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,mem5]
  have base : s6.readReg64 .x3 = q.start := by
    simp [ef5,ef4,ef3,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,data,ptr3,first,address] <;> rfl
  have rem : s6.readReg64 .x4 = word q.count := by
    simp [ef5,ef4,ef3,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,data,ptr3,count]
  have key : s6.readReg64 .x2 = q.drbg := by
    simp [ef5,ef4,ef3,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6];exact drbg
  have f6 : Fetched b d q.fixed 6 s6 := fetch_step 6 (by decide) pc6 live6 (by rw [mem6]; exact code) (by
      change [DataAccess.mk true (s6.sp+8) 8] = _
      rw [sp6];rfl)
  obtain ⟨s7,step6⟩ : ∃ v, v = retire d 6 s6 := ⟨_,rfl⟩
  have seg7 : Segment b d q.fixed 3 t 7 s7 := by rw [step6]; exact .snoc seg6 f6
  have ef6 := step6.trans (effect6 d s6 (by unfold State.spAligned at aligned ⊢;rw [sp6];rwa [sp3] at aligned) (by rw [sp6,mem6];exact acc.store g 8 (by decide)))
  have pc7 : s7.pc = b+28 := by simp [ef6,pc6,BitVec.add_assoc,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6]
  have live7 : s7.status = .Running := by simp [ef6,live6,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6]
  have sp7 : s7.sp = q.sp := by simp [ef6,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6];exact sp6
  have wm : s7.mem = t.mem.write64 (q.sp+8) q.drbg := by
    rw [ef6,sp6,key,mem6];rfl
  have ch7 : Delta q.Scratch t.mem s7.mem := by
    rw [wm];exact (Delta.refl _ _).push g 8 (by decide) _
  have base' : s7.readReg64 .x3 = q.start := by simp [ef6,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6];exact base
  have rem' : s7.readReg64 .x4 = word q.count := by simp [ef6,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6];exact rem
  have f7 : Fetched b d q.fixed 7 s7 := fetch_step 7 (by decide) pc7 live7 (loaded s7 ch7) (by
      change [DataAccess.mk true (s7.sp+16) 8] = _
      rw [sp7];rfl)
  obtain ⟨s8,step7⟩ : ∃ v, v = retire d 7 s7 := ⟨_,rfl⟩
  have seg8 : Segment b d q.fixed 3 t 8 s8 := by rw [step7]; exact .snoc seg7 f7
  have ef7 := step7.trans (effect7 d s7 (by unfold State.spAligned at aligned ⊢;rw [sp7];rwa [sp3] at aligned) (by rw [sp7];exact (ch7.pass acc).store g 16 (by decide)))
  have pc8 : s8.pc = b+32 := by simp [ef7,pc7,BitVec.add_assoc,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6]
  have live8 : s8.status = .Running := by simp [ef7,live7,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6]
  have sp8 : s8.sp = q.sp := by simp [ef7,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6];exact sp7
  have wm2 : s8.mem = s7.mem.write64 (q.sp+16) q.start := by
    rw [ef7,sp7,base'];rfl
  have mem8 : s8.mem = setup q t.mem := by rw [wm2,wm];rfl
  refine ⟨s8,seg8,live8,pc8,mem8,?_,?_,?_⟩
  · exact sp8
  · simp [ef7,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6];exact rem'
  · simp only [ef7,ef6,ef5,ef4,ef3]
    exact ⟨rfl,by intro j; interval_cases j <;> rfl⟩

end Libp2p.Shuffle.ARM64
