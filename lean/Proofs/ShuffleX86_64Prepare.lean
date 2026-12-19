import Proofs.ShuffleStack
import Proofs.ShuffleX86_64Swap
import X86.Theorems

namespace Libp2p.Shuffle.X86_64
open X86 Crypto.X86_64

variable {b : Word} {d r f : Relocation} {s t : Cpu}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000

variable {q : Layout}

theorem Segment.append {i j k : Nat} {p : Plan} {v : Cpu}
    (xs : Segment b d p i s j t) (ys : Segment b d p j t k v) :
    Segment b d p i s k v := by
  induction ys with
  | start => exact xs
  | snoc _ f ih => exact .snoc ih f


theorem prepare (pc8 : t.rip = b+31) (live8 : t.ms = none)
    (code : codeAt b d t.mem)
    (g : q.Valid)
    (loaded : ∀ v : Cpu, Delta q.Scratch (byteView t.mem) (byteView v.mem) → codeAt b d v.mem)
    (sp8 : t.regs.rsp = q.sp) :
    ∃ v, Segment b d q.fixed 8 t 11 v ∧
      v.ms = none ∧ v.rip = b+44 ∧
      (byteView v.mem) = prep q (byteView t.mem) (t.regs.rcx) ∧
      v.regs.rsp = q.sp ∧ saved t v := by
  have seg8 : Segment b d q.fixed 8 t 8 t := .start
  have f8 : Fetched b d q.fixed 8 t := fetch_step 8 (by decide) pc8 live8 code (by
      change operands ⟨.mov .q (.mem {base := some .rsp}) (.reg .rcx), 4⟩ t = _
      simp only [operands,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
        Ea.addr,Ea.offset,Regs.get,Scale.toVal,sp8,show ∀ x : Val, x + 0 = x by intro x;exact BitVec.add_zero x,BitVec.add_zero]
      rfl)
  obtain ⟨s9,step8⟩ : ∃ v, v = execute d 8 t := ⟨_,rfl⟩
  have seg9 : Segment b d q.fixed 8 t 9 s9 := by rw [step8]; exact .snoc seg8 f8
  have ef8 := step8.trans (effect8 d t live8)
  have pc9 : s9.rip = b+35 := by simp [ef8,pc8,BitVec.add_assoc,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes]
  have live9 : s9.ms = none := by simp [ef8,live8,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes]
  have sp9 : s9.regs.rsp = q.sp := by simp [ef8,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes,Cpu.writeMem];exact sp8
  have mem9 : (byteView s9.mem) = (byteView t.mem).write64 q.sp (t.regs.rcx) := by
    rw [ef8,sp8];exact byteView_write64 _ _ _
  have ch9 : Delta q.Scratch (byteView t.mem) (byteView s9.mem) := by
    rw [mem9]
    exact (Delta.refl _ _).store _ _ g.inner.slot (fun _ h => .inl (g.slot h))
  have f9 : Fetched b d q.fixed 9 s9 := fetch_step 9 (by decide) pc9 live9 (loaded s9 ch9) rfl
  obtain ⟨s10,step9⟩ : ∃ v, v = execute d 9 s9 := ⟨_,rfl⟩
  have seg10 : Segment b d q.fixed 8 t 10 s10 := by rw [step9]; exact .snoc seg9 f9
  have ef9 := step9.trans (effect9 d s9 live9)
  have pc10 : s10.rip = b+39 := by simp [ef9,pc9,BitVec.add_assoc,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes]
  have live10 : s10.ms = none := by simp [ef9,live9,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes]
  have sp10 : s10.regs.rsp = q.sp := by simp [ef9,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes,Cpu.writeMem];exact sp9
  have mem10 : s10.mem = s9.mem := by simp [ef9,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes,Cpu.writeMem]
  have ch10 : Delta q.Scratch (byteView t.mem) (byteView s10.mem) := by rw [mem10];exact ch9
  have rem : s10.regs.rcx = t.regs.rcx - 1 := by
    simp [ef9,ef8,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes,Cpu.writeMem]
  have f10 : Fetched b d q.fixed 10 s10 := fetch_step 10 (by decide) pc10 live10 (loaded s10 ch10) (by
      change operands ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rcx), 5⟩ s10 = _
      simp only [operands,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
        Ea.addr,Ea.offset,Regs.get,Scale.toVal,sp10,show ∀ x : Val, x + 0 = x by intro x;exact BitVec.add_zero x,BitVec.add_zero]
      rfl)
  obtain ⟨s11,step10⟩ : ∃ v, v = execute d 10 s10 := ⟨_,rfl⟩
  have seg11 : Segment b d q.fixed 8 t 11 s11 := by rw [step10]; exact .snoc seg10 f10
  have ef10 := step10.trans (effect10 d s10 live10)
  have pc11 : s11.rip = b+44 := by simp [ef10,pc10,BitVec.add_assoc,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes]
  have live11 : s11.ms = none := by simp [ef10,live10,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes]
  have sp11 : s11.regs.rsp = q.sp := by simp [ef10,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes,Cpu.writeMem];exact sp10
  have store : (byteView s11.mem) = (byteView s10.mem).write64 (q.sp+24) (t.regs.rcx-1) := by
    rw [ef10,sp10,rem];exact byteView_write64 _ _ _
  have mem11 : (byteView s11.mem) = prep q (byteView t.mem) (t.regs.rcx) := by rw [store,mem10,mem9];rfl
  refine ⟨s11,seg11,live11,pc11,mem11,?_,?_⟩
  · exact sp11
  · simp only [ef10,ef9,ef8]
    exact ⟨rfl,by intro j; interval_cases j <;> rfl⟩

end Libp2p.Shuffle.X86_64
