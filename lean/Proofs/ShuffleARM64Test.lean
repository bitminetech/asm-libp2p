import Proofs.ShuffleARM64Steps

namespace Libp2p.Shuffle.ARM64
open Arm64 Crypto.ARM64.Imported

variable {b : Word} {d r f : Relocation} {s t : State}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000

variable {q : Layout}
open VarintLength.ARM64 (compareFlags compare_carry)
theorem condition (x : Word) :
    (!( (compareFlags x 1#64).c && !(compareFlags x 1#64).z)) = decide (x.toNat ≤ 1) := by
  rw [compare_carry,ShellSize.ARM64.compare_zero]
  apply Bool.eq_iff_iff.mpr
  simp
  have eq : x = 1#64 ↔ x.toNat = 1 :=
    ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
  rw [eq]
  omega

theorem test (pc8 : t.pc = b+32) (live8 : t.status = .Running)
    (code : loaded b d t.mem) :
    ∃ v, Segment b d q.fixed 8 t 10 v ∧
      v.status = .Running ∧ v.pc = b + (if (t.readReg64 .x4).toNat ≤ 1 then 96 else 40) ∧
      v.mem = t.mem ∧ v.sp = t.sp ∧ v.readReg64 .x4 = t.readReg64 .x4 ∧ kept t v := by
  have seg8 : Segment b d q.fixed 8 t 8 t := .start
  have f8 : Fetched b d q.fixed 8 t := fetch_step 8 (by decide) pc8 live8 code rfl
  obtain ⟨s9,step8⟩ : ∃ v, v = retire d 8 t := ⟨_,rfl⟩
  have seg9 : Segment b d q.fixed 8 t 9 s9 := by rw [step8]; exact .snoc seg8 f8
  have ef8 := step8.trans (effect8 d t )
  have pc9 : s9.pc = b+36 := by simp [ef8,pc8,BitVec.add_assoc,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x5,Reg.x6]
  have live9 : s9.status = .Running := by simp [ef8,live8,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x5,Reg.x6]
  have mem9 : s9.mem = t.mem := by simp [ef8,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x5,Reg.x6]
  have f9 : Fetched b d q.fixed 9 s9 := fetch_step 9 (by decide) pc9 live9 (by rw [mem9]; exact code) rfl
  obtain ⟨s10,step9⟩ : ∃ v, v = retire d 9 s9 := ⟨_,rfl⟩
  have seg10 : Segment b d q.fixed 8 t 10 s10 := by rw [step9]; exact .snoc seg9 f9
  have ef9 := step9.trans (effect9 d s9 )
  refine ⟨s10,seg10,?_,?_,?_,?_,?_,?_⟩
  all_goals
    have cond : ((compareFlags (t.readReg64 .x4) 1#64).c = false ∨
      (compareFlags (t.readReg64 .x4) 1#64).z = true) ↔ (t.readReg64 .x4).toNat ≤ 1 := by
      have h := congrArg (· = true) (condition (t.readReg64 .x4))
      simpa using h
  all_goals by_cases small : (t.readReg64 .x4).toNat ≤ 1 <;>
    simp [ef9,ef8,pc8,BitVec.add_assoc,condition,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x5,Reg.x6,live8,cond,small] <;> try exact ⟨rfl,by intro j; interval_cases j <;> rfl⟩

end Libp2p.Shuffle.ARM64
