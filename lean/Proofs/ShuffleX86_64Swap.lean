import Proofs.ShuffleX86_64Load
import X86.Theorems

namespace Libp2p.Shuffle.X86_64
open X86 Crypto.X86_64

variable {b : Word} {d r f : Relocation} {s t : Cpu}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000

variable {q : Layout}

theorem maskWord (v : Val) : v &&& 4294967295#64 = (v.setWidth 32).setWidth 64 := trunc32 v

theorem narrow (v : Peer) : (v.setWidth 64).setWidth 32 = v := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq]

theorem exchangePair (pc17 : t.rip = b+71) (live17 : t.ms = none)
    (code : codeAt b d t.mem)
    (g : q.Valid) (back : canonical (b+25#64) = true)
    (loaded : ∀ v : Cpu, Delta q.Active (byteView t.mem) (byteView v.mem) → codeAt b d v.mem)
    {p k : Nat} (hp : p < q.count) (hk : k < q.count)
    (a17 : t.regs.rax + t.regs.rdx * 4 = q.addr p)
    (b17 : t.regs.rax + t.regs.rcx * 4 = q.addr k) :
    ∃ v, Segment b d (q.plan p k) 17 t 22 v ∧
      v.ms = none ∧ v.rip = b+25 ∧
      (byteView v.mem) = swap q (byteView t.mem) p k ∧
      v.regs.rsp = t.regs.rsp ∧ v.regs.rcx = t.regs.rcx ∧ saved t v := by
  have seg17 : Segment b d (q.plan p k) 17 t 17 t := .start
  have f17 : Fetched b d (q.plan p k) 17 t := fetch_step 17 (by decide) pc17 live17 code (by
      change operands ⟨.mov .d (.reg .r8) (.mem {base := some .rax, index := some .rdx, scale := .s4}), 4⟩ t = _
      simp only [operands,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
        Ea.addr,Ea.offset,Regs.get,Scale.toVal,a17,show ∀ x : Val, x + 0 = x by intro x;exact BitVec.add_zero x,BitVec.add_zero]
      rfl)
  obtain ⟨s18,step17⟩ : ∃ v, v = execute d 17 t := ⟨_,rfl⟩
  have seg18 : Segment b d (q.plan p k) 17 t 18 s18 := by rw [step17]; exact .snoc seg17 f17
  have ef17 := step17.trans (effect17 d t live17)
  have pc18 : s18.rip = b+75 := by simp [ef17,pc17,BitVec.add_assoc,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes]
  have live18 : s18.ms = none := by simp [ef17,live17,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes]
  have mem18 : s18.mem = t.mem := by simp [ef17,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes,Cpu.writeMem]
  have a18 : s18.regs.rax + s18.regs.rdx * 4 = q.addr p := by rw [ef17];exact a17
  have b18 : s18.regs.rax + s18.regs.rcx * 4 = q.addr k := by rw [ef17];exact b17
  have lo18 : s18.regs.r8 = (q.items (byteView t.mem) p).setWidth 64 := by
    rw [ef17]; change Value.trunc .d (t.mem.readSize .d (t.regs.rax + t.regs.rdx * 4)) = _
    rw [trunc32,a17,byteView_read32];rfl
  have f18 : Fetched b d (q.plan p k) 18 s18 := fetch_step 18 (by decide) pc18 live18 (by rw [mem18]; exact code) (by
      change operands ⟨.mov .d (.reg .r9) (.mem {base := some .rax, index := some .rcx, scale := .s4}), 4⟩ s18 = _
      simp only [operands,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
        Ea.addr,Ea.offset,Regs.get,Scale.toVal,b18,show ∀ x : Val, x + 0 = x by intro x;exact BitVec.add_zero x,BitVec.add_zero]
      rfl)
  obtain ⟨s19,step18⟩ : ∃ v, v = execute d 18 s18 := ⟨_,rfl⟩
  have seg19 : Segment b d (q.plan p k) 17 t 19 s19 := by rw [step18]; exact .snoc seg18 f18
  have ef18 := step18.trans (effect18 d s18 live18)
  have pc19 : s19.rip = b+79 := by simp [ef18,pc18,BitVec.add_assoc,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes]
  have live19 : s19.ms = none := by simp [ef18,live18,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes]
  have mem19 : s19.mem = t.mem := by simp [ef18,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes,Cpu.writeMem,mem18]
  have a19 : s19.regs.rax + s19.regs.rdx * 4 = q.addr p := by rw [ef18];exact a18
  have b19 : s19.regs.rax + s19.regs.rcx * 4 = q.addr k := by rw [ef18];exact b18
  have hi19 : s19.regs.r9 = (q.items (byteView t.mem) k).setWidth 64 := by
    rw [ef18]; change Value.trunc .d (s18.mem.readSize .d (s18.regs.rax + s18.regs.rcx * 4)) = _
    rw [trunc32,b18,mem18,byteView_read32];rfl
  have lo19 : s19.regs.r8 = (q.items (byteView t.mem) p).setWidth 64 := by rw [ef18];exact lo18
  have f19 : Fetched b d (q.plan p k) 19 s19 := fetch_step 19 (by decide) pc19 live19 (by rw [mem19]; exact code) (by
      change operands ⟨.mov .d (.mem {base := some .rax, index := some .rdx, scale := .s4}) (.reg .r9), 4⟩ s19 = _
      simp only [operands,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
        Ea.addr,Ea.offset,Regs.get,Scale.toVal,a19,show ∀ x : Val, x + 0 = x by intro x;exact BitVec.add_zero x,BitVec.add_zero]
      rfl)
  obtain ⟨s20,step19⟩ : ∃ v, v = execute d 19 s19 := ⟨_,rfl⟩
  have seg20 : Segment b d (q.plan p k) 17 t 20 s20 := by rw [step19]; exact .snoc seg19 f19
  have ef19 := step19.trans (effect19 d s19 live19)
  have pc20 : s20.rip = b+83 := by simp [ef19,pc19,BitVec.add_assoc,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes]
  have live20 : s20.ms = none := by simp [ef19,live19,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes]
  have a20 : s20.regs.rax + s20.regs.rdx * 4 = q.addr p := by rw [ef19];exact a19
  have b20 : s20.regs.rax + s20.regs.rcx * 4 = q.addr k := by rw [ef19];exact b19
  have lo20 : s20.regs.r8 = (q.items (byteView t.mem) p).setWidth 64 := by rw [ef19];exact lo19
  have store19 : (byteView s20.mem) = (byteView s19.mem).write32 (q.addr p) (q.items (byteView t.mem) k) := by
    rw [ef19,a19,hi19,maskWord,narrow]
    exact byteView_write32 _ _ _
  have ch20 : Delta q.Active (byteView t.mem) (byteView s20.mem) := by
    rw [store19,mem19];exact  (Delta.refl _ _).put g hp _
  have f20 : Fetched b d (q.plan p k) 20 s20 := fetch_step 20 (by decide) pc20 live20 (loaded s20 ch20) (by
      change operands ⟨.mov .d (.mem {base := some .rax, index := some .rcx, scale := .s4}) (.reg .r8), 4⟩ s20 = _
      simp only [operands,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
        Ea.addr,Ea.offset,Regs.get,Scale.toVal,b20,show ∀ x : Val, x + 0 = x by intro x;exact BitVec.add_zero x,BitVec.add_zero]
      rfl)
  obtain ⟨s21,step20⟩ : ∃ v, v = execute d 20 s20 := ⟨_,rfl⟩
  have seg21 : Segment b d (q.plan p k) 17 t 21 s21 := by rw [step20]; exact .snoc seg20 f20
  have ef20 := step20.trans (effect20 d s20 live20)
  have pc21 : s21.rip = b+87 := by simp [ef20,pc20,BitVec.add_assoc,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes]
  have live21 : s21.ms = none := by simp [ef20,live20,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes]
  have store20 : (byteView s21.mem) = (byteView s20.mem).write32 (q.addr k) (q.items (byteView t.mem) p) := by
    rw [ef20,b20,lo20,maskWord,narrow]
    exact byteView_write32 _ _ _
  have ch21 : Delta q.Active (byteView t.mem) (byteView s21.mem) := by
    rw [store20];exact ch20.put g hk _
  have f21 : Fetched b d (q.plan p k) 21 s21 := fetch_step 21 (by decide) pc21 live21 (loaded s21 ch21) rfl
  obtain ⟨s22,step21⟩ : ∃ v, v = execute d 21 s21 := ⟨_,rfl⟩
  have seg22 : Segment b d (q.plan p k) 17 t 22 s22 := by rw [step21]; exact .snoc seg21 f21
  have ef21 := step21.trans (effect21 d s21 live21)
  have jump : s22 = s21.setRip (b+25#64) := by
    rw [ef21,pc21,BitVec.add_assoc,BitVec.add_assoc]
    change Cpu.setRipChecked _ (b+25#64) = _
    simp [Cpu.setRipChecked,back,Cpu.setRip]
  refine ⟨s22,seg22,?_,?_,?_,?_,?_,?_⟩
  · rw [jump];exact live21
  · rw [jump];rfl
  · change (byteView s22.mem) = _
    rw [jump]
    change (byteView s21.mem) = _
    rw [store20,store19,mem19];rfl
  · rw [jump,ef20,ef19,ef18,ef17];rfl
  · rw [jump,ef20,ef19,ef18,ef17];rfl
  · simp only [jump,ef20,ef19,ef18,ef17]
    exact ⟨rfl,by intro j; interval_cases j <;> rfl⟩

end Libp2p.Shuffle.X86_64
