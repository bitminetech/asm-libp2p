import Proofs.ShuffleARM64Test

namespace Libp2p.Shuffle.ARM64
open Arm64 Crypto.ARM64.Imported

variable {b : Word} {d r f : Relocation} {s t : State}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000

variable {q : Layout}
theorem loadPair (pc16 : t.pc = b+64) (live16 : t.status = .Running)
    (code : loaded b d t.mem) (g : q.Valid) (acc : q.Access t.mem)
    (aligned : t.spAligned = true) (sp16 : t.sp = q.sp) (p k : Nat)
    (sel : t.mem.read64 q.sp = word p) (first : t.mem.read64 (q.sp+16#64) = q.start)
    (last : t.mem.read64 (q.sp+24#64) = word k) :
    ∃ v, Segment b d (q.plan p k) 16 t 19 v ∧
      v.status = .Running ∧ v.pc = b+76 ∧ v.mem = t.mem ∧
      v.sp = q.sp ∧ v.readReg64 .x4 = word k ∧
      v.readReg64 .x3 + (v.readReg64 .x2 <<< (2 : Nat)) = q.addr p ∧ v.readReg64 .x3 + (v.readReg64 .x4 <<< (2 : Nat)) = q.addr k ∧ kept t v := by
  have seg16 : Segment b d (q.plan p k) 16 t 16 t := .start
  have f16 : Fetched b d (q.plan p k) 16 t := fetch_step 16 (by decide) pc16 live16 code (by
      change [DataAccess.mk false (t.sp+0) 8] = _
      rw [sp16,show ∀ x : Word, x + 0 = x from fun _ => BitVec.add_zero _];rfl)
  obtain ⟨s17,step16⟩ : ∃ v, v = retire d 16 t := ⟨_,rfl⟩
  have seg17 : Segment b d (q.plan p k) 16 t 17 s17 := by rw [step16]; exact .snoc seg16 f16
  have ef16 := step16.trans (effect16 d t aligned (by rw [sp16];simpa [word] using acc.load g 0 (by decide)))
  have pc17 : s17.pc = b+68 := by simp [ef16,pc16,BitVec.add_assoc,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6]
  have live17 : s17.status = .Running := by simp [ef16,live16,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6]
  have mem17 : s17.mem = t.mem := by simp [ef16,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6]
  have sp17 : s17.sp = q.sp := by simp [ef16,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,sp16]
  have f17 : Fetched b d (q.plan p k) 17 s17 := fetch_step 17 (by decide) pc17 live17 (by rw [mem17]; exact code) (by
      change [DataAccess.mk false (s17.sp+16) 8] = _
      rw [sp17];rfl)
  obtain ⟨s18,step17⟩ : ∃ v, v = retire d 17 s17 := ⟨_,rfl⟩
  have seg18 : Segment b d (q.plan p k) 16 t 18 s18 := by rw [step17]; exact .snoc seg17 f17
  have ef17 := step17.trans (effect17 d s17 (by unfold State.spAligned at aligned ⊢;rw [sp17];rwa [sp16] at aligned) (by rw [mem17,sp17];exact acc.load g 16 (by decide)))
  have pc18 : s18.pc = b+72 := by simp [ef17,pc17,BitVec.add_assoc,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6]
  have live18 : s18.status = .Running := by simp [ef17,live17,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6]
  have mem18 : s18.mem = t.mem := by simp [ef17,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,mem17]
  have sp18 : s18.sp = q.sp := by simp [ef17,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,mem17,sp17]
  have f18 : Fetched b d (q.plan p k) 18 s18 := fetch_step 18 (by decide) pc18 live18 (by rw [mem18]; exact code) (by
      change [DataAccess.mk false (s18.sp+24) 8] = _
      rw [sp18];rfl)
  obtain ⟨s19,step18⟩ : ∃ v, v = retire d 18 s18 := ⟨_,rfl⟩
  have seg19 : Segment b d (q.plan p k) 16 t 19 s19 := by rw [step18]; exact .snoc seg18 f18
  have ef18 := step18.trans (effect18 d s18 (by unfold State.spAligned at aligned ⊢;rw [sp18];rwa [sp16] at aligned) (by rw [mem18,sp18];exact acc.load g 24 (by decide)))
  have pc19 : s19.pc = b+76 := by simp [ef18,pc18,BitVec.add_assoc,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6]
  have live19 : s19.status = .Running := by simp [ef18,live18,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6]
  have mem19 : s19.mem = t.mem := by simp [ef18,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,mem18]
  refine ⟨s19,seg19,live19,pc19,mem19,?_,?_,?_,?_,?_⟩
  · simp [ef18,ef17,ef16,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,sp16,address]
  · simp [ef18,ef17,ef16,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,sp16,sel,first,last,address] <;> rfl
  · simp [ef18,ef17,ef16,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,sp16,sel,first,last,address] <;> rfl
  · simp [ef18,ef17,ef16,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,sp16,sel,first,last,address] <;> rfl
  · simp only [ef18,ef17,ef16]
    exact ⟨rfl,by intro j; interval_cases j <;> rfl⟩

end Libp2p.Shuffle.ARM64
