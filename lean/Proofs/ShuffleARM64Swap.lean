import Proofs.ShuffleARM64Load

namespace Libp2p.Shuffle.ARM64
open Arm64 Crypto.ARM64.Imported

variable {b : Word} {d r f : Relocation} {s t : State}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000

variable {q : Layout}
theorem exchangePair (pc19 : t.pc = b+76) (live19 : t.status = .Running)
    (code : loaded b d t.mem)
    (g : q.Valid) (acc : q.Access t.mem)
    (loaded : ∀ v : State, Delta q.Active t.mem v.mem → loaded b d v.mem)
    {p k : Nat} (hp : p < q.count) (hk : k < q.count)
    (a19 : t.readReg64 .x3 + (t.readReg64 .x2 <<< (2 : Nat)) = q.addr p)
    (b19 : t.readReg64 .x3 + (t.readReg64 .x4 <<< (2 : Nat)) = q.addr k) :
    ∃ v, Segment b d (q.plan p k) 19 t 24 v ∧
      v.status = .Running ∧ v.pc = b+32 ∧
      v.mem = swap q t.mem p k ∧
      v.sp = t.sp ∧ v.readReg64 .x4 = t.readReg64 .x4 ∧ kept t v := by
  have seg19 : Segment b d (q.plan p k) 19 t 19 t := .start
  have f19 : Fetched b d (q.plan p k) 19 t := fetch_step 19 (by decide) pc19 live19 code (by
      change [DataAccess.mk false (t.readReg64 .x3 + (t.readReg64 .x2 <<< (2 : Nat))) 4] = _
      rw [a19];rfl)
  obtain ⟨s20,step19⟩ : ∃ v, v = retire d 19 t := ⟨_,rfl⟩
  have seg20 : Segment b d (q.plan p k) 19 t 20 s20 := by rw [step19]; exact .snoc seg19 f19
  have ef19 := step19.trans (effect19 d t (by rw [a19];exact acc.readCell g hp))
  have pc20 : s20.pc = b+80 := by simp [ef19,pc19,BitVec.add_assoc,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6]
  have live20 : s20.status = .Running := by simp [ef19,live19,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6]
  have mem20 : s20.mem = t.mem := by simp [ef19,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6]
  have a20 : s20.readReg64 .x3 + (s20.readReg64 .x2 <<< (2 : Nat)) = q.addr p := by rw [ef19];exact a19
  have b20 : s20.readReg64 .x3 + (s20.readReg64 .x4 <<< (2 : Nat)) = q.addr k := by rw [ef19];exact b19
  have lo20 : s20.readReg64 .x5 = (q.items t.mem p).setWidth 64 := by
    rw [ef19,a19];rfl
  have f20 : Fetched b d (q.plan p k) 20 s20 := fetch_step 20 (by decide) pc20 live20 (by rw [mem20]; exact code) (by
      change [DataAccess.mk false (s20.readReg64 .x3 + (s20.readReg64 .x4 <<< (2 : Nat))) 4] = _
      rw [b20];rfl)
  obtain ⟨s21,step20⟩ : ∃ v, v = retire d 20 s20 := ⟨_,rfl⟩
  have seg21 : Segment b d (q.plan p k) 19 t 21 s21 := by rw [step20]; exact .snoc seg20 f20
  have ef20 := step20.trans (effect20 d s20 (by rw [b20,mem20];exact acc.readCell g hk))
  have pc21 : s21.pc = b+84 := by simp [ef20,pc20,BitVec.add_assoc,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6]
  have live21 : s21.status = .Running := by simp [ef20,live20,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6]
  have mem21 : s21.mem = t.mem := by simp [ef20,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,mem20]
  have a21 : s21.readReg64 .x3 + (s21.readReg64 .x2 <<< (2 : Nat)) = q.addr p := by rw [ef20];exact a20
  have b21 : s21.readReg64 .x3 + (s21.readReg64 .x4 <<< (2 : Nat)) = q.addr k := by rw [ef20];exact b20
  have hi21 : s21.readReg64 .x6 = (q.items t.mem k).setWidth 64 := by
    rw [ef20,b20,mem20];rfl
  have lo21 : s21.readReg64 .x5 = (q.items t.mem p).setWidth 64 := by rw [ef20];exact lo20
  have f21 : Fetched b d (q.plan p k) 21 s21 := fetch_step 21 (by decide) pc21 live21 (by rw [mem21]; exact code) (by
      change [DataAccess.mk true (s21.readReg64 .x3 + (s21.readReg64 .x2 <<< (2 : Nat))) 4] = _
      rw [a21];rfl)
  obtain ⟨s22,step21⟩ : ∃ v, v = retire d 21 s21 := ⟨_,rfl⟩
  have seg22 : Segment b d (q.plan p k) 19 t 22 s22 := by rw [step21]; exact .snoc seg21 f21
  have ef21 := step21.trans (effect21 d s21 (by rw [a21,mem21];exact acc.writeCell g hp))
  have pc22 : s22.pc = b+88 := by simp [ef21,pc21,BitVec.add_assoc,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6]
  have live22 : s22.status = .Running := by simp [ef21,live21,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6]
  have a22 : s22.readReg64 .x3 + (s22.readReg64 .x2 <<< (2 : Nat)) = q.addr p := by rw [ef21];exact a21
  have b22 : s22.readReg64 .x3 + (s22.readReg64 .x4 <<< (2 : Nat)) = q.addr k := by rw [ef21];exact b21
  have lo22 : s22.readReg64 .x5 = (q.items t.mem p).setWidth 64 := by rw [ef21];exact lo21
  have store21 : s22.mem = s21.mem.write32 (q.addr p) (q.items t.mem k) := by
    rw [ef21,a21,hi21]
    rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq];rfl
  have ch22 : Delta q.Active t.mem s22.mem := by
    rw [store21,mem21];exact  (Delta.refl _ _).put g hp _
  have f22 : Fetched b d (q.plan p k) 22 s22 := fetch_step 22 (by decide) pc22 live22 (loaded s22 ch22) (by
      change [DataAccess.mk true (s22.readReg64 .x3 + (s22.readReg64 .x4 <<< (2 : Nat))) 4] = _
      rw [b22];rfl)
  obtain ⟨s23,step22⟩ : ∃ v, v = retire d 22 s22 := ⟨_,rfl⟩
  have seg23 : Segment b d (q.plan p k) 19 t 23 s23 := by rw [step22]; exact .snoc seg22 f22
  have ef22 := step22.trans (effect22 d s22 (by rw [b22];exact (ch22.pass acc).writeCell g hk))
  have pc23 : s23.pc = b+92 := by simp [ef22,pc22,BitVec.add_assoc,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6]
  have live23 : s23.status = .Running := by simp [ef22,live22,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6]
  have store22 : s23.mem = s22.mem.write32 (q.addr k) (q.items t.mem p) := by
    rw [ef22,b22,lo22]
    rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq];rfl
  have ch23 : Delta q.Active t.mem s23.mem := by
    rw [store22];exact ch22.put g hk _
  have f23 : Fetched b d (q.plan p k) 23 s23 := fetch_step 23 (by decide) pc23 live23 (loaded s23 ch23) rfl
  obtain ⟨s24,step23⟩ : ∃ v, v = retire d 23 s23 := ⟨_,rfl⟩
  have seg24 : Segment b d (q.plan p k) 19 t 24 s24 := by rw [step23]; exact .snoc seg23 f23
  have ef23 := step23.trans (effect23 d s23 )
  refine ⟨s24,seg24,?_,?_,?_,?_,?_,?_⟩
  · simp [ef23,live23]
  · simp [ef23,pc23,BitVec.add_assoc]
  · change s24.mem = _
    simp only [ef23,mem_set_pc,store22,store21,mem21,swap]
  · rw [ef23,ef22,ef21,ef20,ef19];rfl
  · rw [ef23,ef22,ef21,ef20,ef19];rfl
  · simp only [ef23,ef22,ef21,ef20,ef19]
    exact ⟨rfl,by intro j; interval_cases j <;> rfl⟩

end Libp2p.Shuffle.ARM64
