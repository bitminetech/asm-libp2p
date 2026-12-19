import Proofs.ShuffleX86_64Steps
import X86.Theorems

namespace Libp2p.Shuffle.X86_64
open X86 Crypto.X86_64

variable {b : Word} {d r f : Relocation} {s t : Cpu}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000

variable {q : Layout}
theorem condition (x : Word) (f : Flags) :
    Cc.eval .be (Flags.sub .q x 1#64 f) = decide (x.toNat ≤ 1) := by
  simp [Cc.eval,Flags.sub,Flags.subCF,Value.uval,Flags.fromResult,Flags.subResult,Value.isZero]
  apply Bool.eq_iff_iff.mpr
  simp
  have eq : x = 1#64 ↔ x.toNat = 1 :=
    ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
  have sub : x - 1#64 = 0#64 ↔ x = 1#64 := by
    constructor
    · intro h; rw [← BitVec.sub_add_cancel x 1#64,h,BitVec.zero_add]
    · intro h;rw [h,BitVec.sub_self]
  rw [sub,eq]
  omega

theorem test (pc6 : t.rip = b+25) (live6 : t.ms = none)
    (code : codeAt b d t.mem) (target : canonical (b+89#64) = true) :
    ∃ v, Segment b d q.fixed 6 t 8 v ∧
      v.ms = none ∧ v.rip = b + (if (t.regs.rcx).toNat ≤ 1 then 89 else 31) ∧
      v.mem = t.mem ∧ v.regs.rsp = t.regs.rsp ∧ v.regs.rcx = t.regs.rcx ∧ saved t v := by
  have seg6 : Segment b d q.fixed 6 t 6 t := .start
  have f6 : Fetched b d q.fixed 6 t := fetch_step 6 (by decide) pc6 live6 code rfl
  obtain ⟨s7,step6⟩ : ∃ v, v = execute d 6 t := ⟨_,rfl⟩
  have seg7 : Segment b d q.fixed 6 t 7 s7 := by rw [step6]; exact .snoc seg6 f6
  have ef6 := step6.trans (effect6 d t live6)
  have pc7 : s7.rip = b+29 := by simp [ef6,pc6,BitVec.add_assoc,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes]
  have live7 : s7.ms = none := by simp [ef6,live6,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes]
  have mem7 : s7.mem = t.mem := by simp [ef6,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes]
  have f7 : Fetched b d q.fixed 7 s7 := fetch_step 7 (by decide) pc7 live7 (by rw [mem7]; exact code) rfl
  obtain ⟨s8,step7⟩ : ∃ v, v = execute d 7 s7 := ⟨_,rfl⟩
  have seg8 : Segment b d q.fixed 6 t 8 s8 := by rw [step7]; exact .snoc seg7 f7
  have ef7 := step7.trans (effect7 d s7 live7)
  refine ⟨s8,seg8,?_,?_,?_,?_,?_,?_⟩
  all_goals by_cases small : (t.regs.rcx).toNat ≤ 1 <;>
    simp [ef7,ef6,pc6,BitVec.add_assoc,condition,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes,live6,target,Cpu.setRipChecked,small] <;> try exact ⟨rfl,by intro j; interval_cases j <;> rfl⟩

end Libp2p.Shuffle.X86_64
