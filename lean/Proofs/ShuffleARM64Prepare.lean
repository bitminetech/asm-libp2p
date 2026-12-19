import Proofs.ShuffleStack
import Proofs.ShuffleARM64Swap

namespace Libp2p.Shuffle.ARM64
open Arm64 Crypto.ARM64.Imported

variable {b : Word} {d r f : Relocation} {s t : State}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000

variable {q : Layout}

theorem Segment.append {i j k : Nat} {p : Plan} {v : State}
    (xs : Segment b d p i s j t) (ys : Segment b d p j t k v) :
    Segment b d p i s k v := by
  induction ys with
  | start => exact xs
  | snoc _ f ih => exact .snoc ih f


theorem prepare (pc10 : t.pc = b+40) (live10 : t.status = .Running)
    (code : loaded b d t.mem)
    (g : q.Valid) (acc : q.Access t.mem) (aligned : t.spAligned = true)
    (loaded : ∀ v : State, Delta q.Scratch t.mem v.mem → loaded b d v.mem)
    (sp10 : t.sp = q.sp) :
    ∃ v, Segment b d q.fixed 10 t 13 v ∧
      v.status = .Running ∧ v.pc = b+52 ∧
      v.mem = prep q t.mem (t.readReg64 .x4) ∧
      v.sp = q.sp ∧ kept t v := by
  have seg10 : Segment b d q.fixed 10 t 10 t := .start
  have f10 : Fetched b d q.fixed 10 t := fetch_step 10 (by decide) pc10 live10 code (by
      change [DataAccess.mk true (t.sp+0) 8] = _
      rw [sp10,show ∀ x : Word, x + 0 = x from fun _ => BitVec.add_zero _];rfl)
  obtain ⟨s11,step10⟩ : ∃ v, v = retire d 10 t := ⟨_,rfl⟩
  have seg11 : Segment b d q.fixed 10 t 11 s11 := by rw [step10]; exact .snoc seg10 f10
  have ef10 := step10.trans (effect10 d t aligned (by rw [sp10];simpa [word] using acc.store g 0 (by decide)))
  have pc11 : s11.pc = b+44 := by simp [ef10,pc10,BitVec.add_assoc,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6]
  have live11 : s11.status = .Running := by simp [ef10,live10,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6]
  have sp11 : s11.sp = q.sp := by simp [ef10,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6];exact sp10
  have mem11 : s11.mem = t.mem.write64 q.sp (t.readReg64 .x4) := by
    rw [ef10,sp10];rfl
  have ch11 : Delta q.Scratch t.mem s11.mem := by
    rw [mem11]
    exact (Delta.refl _ _).store _ _ g.inner.slot (fun _ h => .inl (g.slot h))
  have f11 : Fetched b d q.fixed 11 s11 := fetch_step 11 (by decide) pc11 live11 (loaded s11 ch11) rfl
  obtain ⟨s12,step11⟩ : ∃ v, v = retire d 11 s11 := ⟨_,rfl⟩
  have seg12 : Segment b d q.fixed 10 t 12 s12 := by rw [step11]; exact .snoc seg11 f11
  have ef11 := step11.trans (effect11 d s11 )
  have pc12 : s12.pc = b+48 := by simp [ef11,pc11,BitVec.add_assoc,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6]
  have live12 : s12.status = .Running := by simp [ef11,live11,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6]
  have sp12 : s12.sp = q.sp := by simp [ef11,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6];exact sp11
  have mem12 : s12.mem = s11.mem := by simp [ef11,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6]
  have ch12 : Delta q.Scratch t.mem s12.mem := by rw [mem12];exact ch11
  have rem : s12.readReg64 .x4 = t.readReg64 .x4 - 1 := by
    simp [ef11,ef10,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6]
  have f12 : Fetched b d q.fixed 12 s12 := fetch_step 12 (by decide) pc12 live12 (loaded s12 ch12) (by
      change [DataAccess.mk true (s12.sp+24) 8] = _
      rw [sp12];rfl)
  obtain ⟨s13,step12⟩ : ∃ v, v = retire d 12 s12 := ⟨_,rfl⟩
  have seg13 : Segment b d q.fixed 10 t 13 s13 := by rw [step12]; exact .snoc seg12 f12
  have ef12 := step12.trans (effect12 d s12 (by unfold State.spAligned at aligned ⊢;rw [sp12];rwa [sp10] at aligned) (by rw [sp12];exact (ch12.pass acc).store g 24 (by decide)))
  have pc13 : s13.pc = b+52 := by simp [ef12,pc12,BitVec.add_assoc,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6]
  have live13 : s13.status = .Running := by simp [ef12,live12,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6]
  have sp13 : s13.sp = q.sp := by simp [ef12,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6];exact sp12
  have store : s13.mem = s12.mem.write64 (q.sp+24) (t.readReg64 .x4-1) := by
    rw [ef12,sp12,rem];rfl
  have mem13 : s13.mem = prep q t.mem (t.readReg64 .x4) := by rw [store,mem12,mem11];rfl
  refine ⟨s13,seg13,live13,pc13,mem13,?_,?_⟩
  · exact sp13
  · simp only [ef12,ef11,ef10]
    exact ⟨rfl,by intro j; interval_cases j <;> rfl⟩

end Libp2p.Shuffle.ARM64
