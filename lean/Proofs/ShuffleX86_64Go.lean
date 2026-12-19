import Proofs.ShuffleX86_64Prepare
import X86.Theorems

namespace Libp2p.Shuffle.X86_64
open X86 Crypto.X86_64

variable {b : Word} {d r f : Relocation} {s t : Cpu}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000

variable {q : Layout}

def enterMem (q : Layout) (b : Val) (m : Arm64.Memory) := m.write64 (q.sp-8) (b+57)


theorem go (pc11 : t.rip = b+44) (live11 : t.ms = none)
    (code : codeAt b d t.mem)
    (target : canonical (draw b d) = true)
    (sp11 : t.regs.rsp = q.sp) (slots : Slots q (byteView t.mem)) :
    ∃ v, Segment b d q.fixed 11 t 14 v ∧
      v.rip = draw b d ∧ v.ms = none ∧ v.regs.rsp = q.sp - 8 ∧
      v.regs.rdi = q.drbg ∧ v.regs.rsi = q.sp ∧
      v.mem.readSize .q v.regs.rsp = b+57 ∧
      (byteView v.mem) = enterMem q b (byteView t.mem) ∧ saved t v := by
  have seg11 : Segment b d q.fixed 11 t 11 t := .start
  have f11 : Fetched b d q.fixed 11 t := fetch_step 11 (by decide) pc11 live11 code (by
      change operands ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 8}), 5⟩ t = _
      simp only [operands,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
        Ea.addr,Ea.offset,Regs.get,Scale.toVal,sp11,show ∀ x : Val, x + 0 = x by intro x;exact BitVec.add_zero x,BitVec.add_zero]
      rfl)
  obtain ⟨s12,step11⟩ : ∃ v, v = execute d 11 t := ⟨_,rfl⟩
  have seg12 : Segment b d q.fixed 11 t 12 s12 := by rw [step11]; exact .snoc seg11 f11
  have ef11 := step11.trans (effect11 d t live11)
  have pc12 : s12.rip = b+49 := by simp [ef11,pc11,BitVec.add_assoc,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes]
  have live12 : s12.ms = none := by simp [ef11,live11,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes]
  have mem12 : s12.mem = t.mem := by simp [ef11,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes]
  have f12 : Fetched b d q.fixed 12 s12 := fetch_step 12 (by decide) pc12 live12 (by rw [mem12]; exact code) rfl
  obtain ⟨s13,step12⟩ : ∃ v, v = execute d 12 s12 := ⟨_,rfl⟩
  have seg13 : Segment b d q.fixed 11 t 13 s13 := by rw [step12]; exact .snoc seg12 f12
  have ef12 := step12.trans (effect12 d s12 live12)
  have pc13 : s13.rip = b+52 := by simp [ef12,pc12,BitVec.add_assoc,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes]
  have live13 : s13.ms = none := by simp [ef12,live12,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes]
  have mem13 : s13.mem = t.mem := by simp [ef12,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes,mem12]
  have sp13 : s13.regs.rsp = q.sp := by rw [ef12,ef11];exact sp11
  have f13 : Fetched b d q.fixed 13 s13 := fetch_step 13 (by decide) pc13 live13 (by rw [mem13]; exact code) (by change some [Crypto.ARM64.Imported.DataAccess.mk true (s13.regs.rsp-8) 8] = _;rw [sp13];rfl)
  obtain ⟨s14,step13⟩ : ∃ v, v = execute d 13 s13 := ⟨_,rfl⟩
  have seg14 : Segment b d q.fixed 11 t 14 s14 := by rw [step13]; exact .snoc seg13 f13

  have ret : s13.rip + 5 = b + 57 := by rw [pc13,BitVec.add_assoc];rfl
  have dst : canonical (s13.rip + 5 + d.signExtend 64) = true := by rw [ret];exact target
  have call := RandomBlock.X86_64.enter s13 live13 _ dst
  rw [← show s14 = step ⟨.call (.rel (d.signExtend 64)), 5⟩ s13 from step13] at call
  obtain ⟨regs,wm,ip,live,st⟩ := call
  have rsp : s14.regs.rsp = q.sp - 8 := by rw [regs];exact congrArg (· - 8) sp13
  have mem : byteView s14.mem = enterMem q b (byteView t.mem) := by
    rw [wm,byteView_write64,mem13,sp13,ret];rfl
  refine ⟨s14,seg14,?_,live,rsp,?_,?_,?_,mem,st.trans ?_,?_⟩
  · rw [ip,ret];rfl
  · rw [regs,ef12,ef11]
    change t.mem.readSize .q (t.regs.rsp + 8#64) = _
    rw [sp11,byteView_read64];exact slots.drbg
  · rw [regs,ef12,ef11];exact sp11
  · rw [byteView_read64,mem,rsp];exact RandomBlock.store_load _ _ _
  · rw [ef12,ef11];rfl
  · intro r
    rw [regs,ef12,ef11];interval_cases r <;> rfl

end Libp2p.Shuffle.X86_64
