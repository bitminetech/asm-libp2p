import Proofs.ShuffleX86_64Test
import X86.Theorems

namespace Libp2p.Shuffle.X86_64
open X86 Crypto.X86_64

variable {b : Word} {d r f : Relocation} {s t : Cpu}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000

variable {q : Layout}
theorem loadPair (pc14 : t.rip = b+57) (live14 : t.ms = none)
    (code : codeAt b d t.mem)
     (sp14 : t.regs.rsp = q.sp) (p k : Nat)
    (sel : (byteView t.mem).read64 q.sp = word p) (first : (byteView t.mem).read64 (q.sp+16#64) = q.start)
    (last : (byteView t.mem).read64 (q.sp+24#64) = word k) :
    ∃ v, Segment b d (q.plan p k) 14 t 17 v ∧
      v.ms = none ∧ v.rip = b+71 ∧ v.mem = t.mem ∧
      v.regs.rsp = q.sp ∧ v.regs.rcx = word k ∧
      v.regs.rax + v.regs.rdx * 4 = q.addr p ∧ v.regs.rax + v.regs.rcx * 4 = q.addr k ∧ saved t v := by
  have seg14 : Segment b d (q.plan p k) 14 t 14 t := .start
  have f14 : Fetched b d (q.plan p k) 14 t := fetch_step 14 (by decide) pc14 live14 code (by
      change operands ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp}), 4⟩ t = _
      simp only [operands,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
        Ea.addr,Ea.offset,Regs.get,Scale.toVal,sp14,show ∀ x : Val, x + 0 = x by intro x;exact BitVec.add_zero x,BitVec.add_zero]
      rfl)
  obtain ⟨s15,step14⟩ : ∃ v, v = execute d 14 t := ⟨_,rfl⟩
  have seg15 : Segment b d (q.plan p k) 14 t 15 s15 := by rw [step14]; exact .snoc seg14 f14
  have ef14 := step14.trans (effect14 d t live14)
  have pc15 : s15.rip = b+61 := by simp [ef14,pc14,BitVec.add_assoc,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes]
  have live15 : s15.ms = none := by simp [ef14,live14,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes]
  have mem15 : s15.mem = t.mem := by simp [ef14,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes]
  have sp15 : s15.regs.rsp = q.sp := by simp [ef14,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes,sp14]
  have f15 : Fetched b d (q.plan p k) 15 s15 := fetch_step 15 (by decide) pc15 live15 (by rw [mem15]; exact code) (by
      change operands ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 16}), 5⟩ s15 = _
      simp only [operands,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
        Ea.addr,Ea.offset,Regs.get,Scale.toVal,sp15,show ∀ x : Val, x + 0 = x by intro x;exact BitVec.add_zero x,BitVec.add_zero]
      rfl)
  obtain ⟨s16,step15⟩ : ∃ v, v = execute d 15 s15 := ⟨_,rfl⟩
  have seg16 : Segment b d (q.plan p k) 14 t 16 s16 := by rw [step15]; exact .snoc seg15 f15
  have ef15 := step15.trans (effect15 d s15 live15)
  have pc16 : s16.rip = b+66 := by simp [ef15,pc15,BitVec.add_assoc,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes]
  have live16 : s16.ms = none := by simp [ef15,live15,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes]
  have mem16 : s16.mem = t.mem := by simp [ef15,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes,mem15]
  have sp16 : s16.regs.rsp = q.sp := by simp [ef15,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes,mem15,sp15]
  have f16 : Fetched b d (q.plan p k) 16 s16 := fetch_step 16 (by decide) pc16 live16 (by rw [mem16]; exact code) (by
      change operands ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 24}), 5⟩ s16 = _
      simp only [operands,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
        Ea.addr,Ea.offset,Regs.get,Scale.toVal,sp16,show ∀ x : Val, x + 0 = x by intro x;exact BitVec.add_zero x,BitVec.add_zero]
      rfl)
  obtain ⟨s17,step16⟩ : ∃ v, v = execute d 16 s16 := ⟨_,rfl⟩
  have seg17 : Segment b d (q.plan p k) 14 t 17 s17 := by rw [step16]; exact .snoc seg16 f16
  have ef16 := step16.trans (effect16 d s16 live16)
  have pc17 : s17.rip = b+71 := by simp [ef16,pc16,BitVec.add_assoc,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes]
  have live17 : s17.ms = none := by simp [ef16,live16,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes]
  have mem17 : s17.mem = t.mem := by simp [ef16,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes,mem16]
  refine ⟨s17,seg17,live17,pc17,mem17,?_,?_,?_,?_,?_⟩
  · simp [ef16,ef15,ef14,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes,sp14,byteView_read64,show ∀ a : Word, a * 4#64 = a <<< (2 : Nat) by intro a;rw [BitVec.shiftLeft_eq_mul_twoPow];rfl,address]
  · simp [ef16,ef15,ef14,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes,sp14,sel,first,last,byteView_read64,show ∀ a : Word, a * 4#64 = a <<< (2 : Nat) by intro a;rw [BitVec.shiftLeft_eq_mul_twoPow];rfl,address] <;> rfl
  · simp [ef16,ef15,ef14,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes,sp14,sel,first,last,byteView_read64,show ∀ a : Word, a * 4#64 = a <<< (2 : Nat) by intro a;rw [BitVec.shiftLeft_eq_mul_twoPow];rfl,address] <;> rfl
  · simp [ef16,ef15,ef14,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes,sp14,sel,first,last,byteView_read64,show ∀ a : Word, a * 4#64 = a <<< (2 : Nat) by intro a;rw [BitVec.shiftLeft_eq_mul_twoPow];rfl,address] <;> rfl
  · simp only [ef16,ef15,ef14]
    exact ⟨rfl,by intro j; interval_cases j <;> rfl⟩

end Libp2p.Shuffle.X86_64
