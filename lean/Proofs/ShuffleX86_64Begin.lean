import Proofs.ShuffleX86_64Reserve
import X86.Theorems

namespace Libp2p.Shuffle.X86_64
open X86 Crypto.X86_64

variable {b : Word} {d r f : Relocation} {s t : Cpu}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000

variable {q : Layout}

theorem initializeStack (pc1 : t.rip = b+4) (live1 : t.ms = none)
    (code : codeAt b d t.mem)
    (g : q.Valid)
    (loaded : ∀ v : Cpu, Delta q.Scratch (byteView t.mem) (byteView v.mem) → codeAt b d v.mem)
    (sp1 : t.regs.rsp = q.sp) (data : t.regs.rdi = q.dataPtr)
    (ptr1 : t.regs.rsi = q.rangePtr) (drbg : t.regs.rdx = q.drbg)
    (first : (byteView t.mem).read64 q.rangePtr = word q.first)
    (count : (byteView t.mem).read64 (q.rangePtr+8#64) = word q.count) :
    ∃ v, Segment b d q.fixed 1 t 6 v ∧
      v.ms = none ∧ v.rip = b+25 ∧
      (byteView v.mem) = setup q (byteView t.mem) ∧
      v.regs.rsp = q.sp ∧ v.regs.rcx = word q.count ∧ saved t v := by
  have seg1 : Segment b d q.fixed 1 t 1 t := .start
  have f1 : Fetched b d q.fixed 1 t := fetch_step 1 (by decide) pc1 live1 code (by
      change operands ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩ t = _
      simp only [operands,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
        Ea.addr,Ea.offset,Regs.get,Scale.toVal,ptr1,show ∀ x : Val, x + 0 = x by intro x;exact BitVec.add_zero x,BitVec.add_zero]
      rfl)
  obtain ⟨s2,step1⟩ : ∃ v, v = execute d 1 t := ⟨_,rfl⟩
  have seg2 : Segment b d q.fixed 1 t 2 s2 := by rw [step1]; exact .snoc seg1 f1
  have ef1 := step1.trans (effect1 d t live1)
  have pc2 : s2.rip = b+7 := by simp [ef1,pc1,BitVec.add_assoc,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes]
  have live2 : s2.ms = none := by simp [ef1,live1,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes]
  have sp2 : s2.regs.rsp = q.sp := by simp [ef1,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes,Cpu.writeMem];exact sp1
  have ptr2 : s2.regs.rsi = q.rangePtr := by simp [ef1,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes,Cpu.writeMem];exact ptr1
  have mem2 : s2.mem = t.mem := by simp [ef1,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes,Cpu.writeMem]
  have f2 : Fetched b d q.fixed 2 s2 := fetch_step 2 (by decide) pc2 live2 (by rw [mem2]; exact code) (by
      change operands ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 8}), 4⟩ s2 = _
      simp only [operands,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
        Ea.addr,Ea.offset,Regs.get,Scale.toVal,ptr2,show ∀ x : Val, x + 0 = x by intro x;exact BitVec.add_zero x,BitVec.add_zero]
      rfl)
  obtain ⟨s3,step2⟩ : ∃ v, v = execute d 2 s2 := ⟨_,rfl⟩
  have seg3 : Segment b d q.fixed 1 t 3 s3 := by rw [step2]; exact .snoc seg2 f2
  have ef2 := step2.trans (effect2 d s2 live2)
  have pc3 : s3.rip = b+11 := by simp [ef2,pc2,BitVec.add_assoc,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes]
  have live3 : s3.ms = none := by simp [ef2,live2,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes]
  have sp3 : s3.regs.rsp = q.sp := by simp [ef2,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes,Cpu.writeMem];exact sp2
  have mem3 : s3.mem = t.mem := by simp [ef2,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes,Cpu.writeMem,mem2]
  have f3 : Fetched b d q.fixed 3 s3 := fetch_step 3 (by decide) pc3 live3 (by rw [mem3]; exact code) rfl
  obtain ⟨s4,step3⟩ : ∃ v, v = execute d 3 s3 := ⟨_,rfl⟩
  have seg4 : Segment b d q.fixed 1 t 4 s4 := by rw [step3]; exact .snoc seg3 f3
  have ef3 := step3.trans (effect3 d s3 live3)
  have pc4 : s4.rip = b+15 := by simp [ef3,pc3,BitVec.add_assoc,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes]
  have live4 : s4.ms = none := by simp [ef3,live3,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes]
  have sp4 : s4.regs.rsp = q.sp := by simp [ef3,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes,Cpu.writeMem];exact sp3
  have mem4 : s4.mem = t.mem := by simp [ef3,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes,Cpu.writeMem,mem3]
  have base : s4.regs.rax = q.start := by
    simp [ef3,ef2,ef1,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes,Cpu.writeMem,data,ptr1,byteView_read64,show ∀ w : Val, w * 4#64 = w <<< (2 : Nat) by intro w;rw [BitVec.shiftLeft_eq_mul_twoPow];rfl,first,address] <;> rfl
  have rem : s4.regs.rcx = word q.count := by
    simp [ef3,ef2,ef1,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes,Cpu.writeMem,data,ptr1,byteView_read64,show ∀ w : Val, w * 4#64 = w <<< (2 : Nat) by intro w;rw [BitVec.shiftLeft_eq_mul_twoPow];rfl,count]
  have key : s4.regs.rdx = q.drbg := by
    simp [ef3,ef2,ef1,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes,Cpu.writeMem];exact drbg
  have f4 : Fetched b d q.fixed 4 s4 := fetch_step 4 (by decide) pc4 live4 (by rw [mem4]; exact code) (by
      change operands ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rdx), 5⟩ s4 = _
      simp only [operands,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
        Ea.addr,Ea.offset,Regs.get,Scale.toVal,sp4,show ∀ x : Val, x + 0 = x by intro x;exact BitVec.add_zero x,BitVec.add_zero]
      rfl)
  obtain ⟨s5,step4⟩ : ∃ v, v = execute d 4 s4 := ⟨_,rfl⟩
  have seg5 : Segment b d q.fixed 1 t 5 s5 := by rw [step4]; exact .snoc seg4 f4
  have ef4 := step4.trans (effect4 d s4 live4)
  have pc5 : s5.rip = b+20 := by simp [ef4,pc4,BitVec.add_assoc,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes]
  have live5 : s5.ms = none := by simp [ef4,live4,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes]
  have sp5 : s5.regs.rsp = q.sp := by simp [ef4,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes,Cpu.writeMem];exact sp4
  have wm : (byteView s5.mem) = (byteView t.mem).write64 (q.sp+8) q.drbg := by
    rw [ef4,sp4,key];exact (byteView_write64 _ _ _).trans (by rw [mem4])
  have ch5 : Delta q.Scratch (byteView t.mem) (byteView s5.mem) := by
    rw [wm];exact (Delta.refl _ _).push g 8 (by decide) _
  have base' : s5.regs.rax = q.start := by simp [ef4,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes,Cpu.writeMem];exact base
  have rem' : s5.regs.rcx = word q.count := by simp [ef4,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes,Cpu.writeMem];exact rem
  have f5 : Fetched b d q.fixed 5 s5 := fetch_step 5 (by decide) pc5 live5 (loaded s5 ch5) (by
      change operands ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rax), 5⟩ s5 = _
      simp only [operands,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
        Ea.addr,Ea.offset,Regs.get,Scale.toVal,sp5,show ∀ x : Val, x + 0 = x by intro x;exact BitVec.add_zero x,BitVec.add_zero]
      rfl)
  obtain ⟨s6,step5⟩ : ∃ v, v = execute d 5 s5 := ⟨_,rfl⟩
  have seg6 : Segment b d q.fixed 1 t 6 s6 := by rw [step5]; exact .snoc seg5 f5
  have ef5 := step5.trans (effect5 d s5 live5)
  have pc6 : s6.rip = b+25 := by simp [ef5,pc5,BitVec.add_assoc,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes]
  have live6 : s6.ms = none := by simp [ef5,live5,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes]
  have sp6 : s6.regs.rsp = q.sp := by simp [ef5,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes,Cpu.writeMem];exact sp5
  have wm2 : (byteView s6.mem) = (byteView s5.mem).write64 (q.sp+16) q.start := by
    rw [ef5,sp5,base'];exact byteView_write64 _ _ _
  have mem6 : (byteView s6.mem) = setup q (byteView t.mem) := by rw [wm2,wm];rfl
  refine ⟨s6,seg6,live6,pc6,mem6,?_,?_,?_⟩
  · exact sp6
  · simp [ef5,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes,Cpu.writeMem];exact rem'
  · simp only [ef5,ef4,ef3,ef2,ef1]
    exact ⟨rfl,by intro j; interval_cases j <;> rfl⟩

end Libp2p.Shuffle.X86_64
