import Proofs.ShellFlushX86_64MacOSLeave
namespace Libp2p.ShellFlush.X86_64.MacOS
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {τ : Word} {q : ShellConnEvent.Request} {l : ShellDrop.Lease}

theorem roomWord (q : ShellConnEvent.Request) (valid : ShellConnEvent.Valid q) :
    (word q.extent - word q.offset - word q.count).toNat = q.room := by
  have lim := valid.sizeFits
  have enough := valid.within
  unfold ShellConnEvent.Request.room ShellConnEvent.Request.cursor
  unfold ShellConnEvent.Request.cursor at enough
  rw [BitVec.toNat_sub_of_le,BitVec.toNat_sub_of_le] <;>
    simp only [BitVec.le_def,word,BitVec.toNat_ofNat,BitVec.toNat_sub] <;> omega


theorem roomCheck (q : ShellConnEvent.Request) (valid : ShellConnEvent.Valid q) :
    ((word q.extent - word q.offset - word q.count).toNat < 64 ↔ q.room < 64) ∧
    (64 ≤ (word q.extent - word q.offset - word q.count).toNat ↔ 64 ≤ q.room) := by
  simp only [roomWord q valid,iff_self,and_self]

theorem emptyStep
    (e : Boundary r τ b s q l) (safe : Stable (owned τ s q) s.mem m)
    (h : StateAt b s 20 m v)
    (ct : v.regs.rbx = context s)
    (ev : v.regs.rbp = events s) (si : v.regs.rsi = events s)
    (localMem : Stable (temporary τ s) s.mem m) :
    ∃ u, Single r b v (emptyTrace b s) u ∧
      StateAt b s (if used s = 0 then 276 else 33) m u ∧
      u.regs.rbx = context s ∧ u.regs.rbp = events s ∧ u.regs.r13 = word (used s) ∧ u.regs.rsi = events s := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨k6,k7,k8⟩ := held
  have read := (e.read 24 (by decide))
  have eq : m.readSize .q (context s+word 24) = word (used s) := by
    rw [localRead e localMem 24 (by decide)]
    exact (BitVec.ofNat_toNat 64 (s.mem.readSize .q (context s+word 24))).symm
  have small : (word (used s) = 0#64 ↔ used s = 0) := by
    have := e.limit
    rw [← BitVec.toNat_inj]
    simp only [word,BitVec.toNat_ofNat]
    omega
  simp [word] at read eq small
  have ok75 : canonical (b+276#64) = true := e.targets 276 (by decide)
  apply execute (xs:=emptyPath) e
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,instructions,sites,offsets,Cpu.setReg,Regs.set,
    Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
    Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,Flags.logic,Flags.sub,
    Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,fullMask,word,
    BitVec.add_assoc,store,Held,emptyPath,emptyTrace,ip,
    live,stk,mem,im,k6,k7,
    k8,ct,ev,si,ok75,eq,
    read,small]
  all_goals by_cases cond : used s = 0 <;> simp [cond,word,BitVec.add_assoc,Cpu.setRipChecked,Cpu.setRip,ip,live,stk,mem,im,k6,k7,k8,ct,ev,si,ok75,eq,read,small]
theorem roomStep
    (e : Boundary r τ b s q l) (safe : Stable (owned τ s q) s.mem m)
    (h : StateAt b s 33 m v)
    (ct : v.regs.rbx = context s)
    (ev : v.regs.rbp = events s)
    (len : v.regs.r13 = word (used s)) (si : v.regs.rsi = events s)
    (localMem : Stable (temporary τ s) s.mem m) :
    ∃ u, Single r b v (roomTrace b s) u ∧
      StateAt b s (if q.room < 64 then 278 else 59) m u ∧
      u.regs.rbx = context s ∧ u.regs.rbp = events s ∧ u.regs.r13 = word (used s) ∧ u.regs.rax = 1 := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨k6,k7,k8⟩ := held
  have rd0 := (e.header 0 (by decide))
  have val0 : m.readSize .q (events s+word 0) = word q.extent := by
    rw [headerRead e localMem 0 (by decide)]
    simpa [word] using e.extent
  have rd8 := (e.header 8 (by decide))
  have val8 : m.readSize .q (events s+word 8) = word q.offset := by
    rw [headerRead e localMem 8 (by decide)]
    simpa [word] using e.offset
  have rd16 := (e.header 16 (by decide))
  have val16 : m.readSize .q (events s+word 16) = word q.count := by
    rw [headerRead e localMem 16 (by decide)]
    simpa [word] using e.count
  obtain ⟨small,large⟩ := roomCheck q e.valid
  simp [word] at small large rd0 val0 rd8 val8 rd16 val16
  have ok76 : canonical (b+278#64) = true := e.targets 278 (by decide)
  apply execute (xs:=roomPath) e
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,instructions,sites,offsets,Cpu.setReg,Regs.set,
    Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
    Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,Flags.logic,Flags.sub,
    Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,fullMask,word,
    BitVec.add_assoc,store,Held,roomPath,roomTrace,ip,
    live,stk,mem,im,k6,k7,
    k8,ct,ev,len,si,ok76,
    rd0,val0,rd8,val8,rd16,val16,
    Flags.subCF,small,large,Nat.not_le]
  all_goals by_cases cond : q.room < 64 <;> simp [cond,word,BitVec.add_assoc,Cpu.setRipChecked,Cpu.setRip,ip,live,stk,mem,im,k6,k7,k8,ct,ev,len,si,ok76,rd0,val0,rd8,val8,rd16,val16,Flags.subCF,small,large,Nat.not_le]
theorem readyStep
    (e : Boundary r τ b s q l) (safe : Stable (owned τ s q) s.mem m)
    (h : StateAt b s 59 m v)
    (ct : v.regs.rbx = context s)
    (ev : v.regs.rbp = events s)
    (len : v.regs.r13 = word (used s)) :
    ∃ u, Single r b v (readyTrace b s) u ∧
      StateAt b s 65 m u ∧ cursor s 0 (word (used s)) 0 u := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨k6,k7,k8⟩ := held
  apply execute (xs:=readyPath) e
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,instructions,sites,offsets,Cpu.setReg,Regs.set,
    Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
    Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,Flags.logic,Flags.sub,
    Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,fullMask,word,
    BitVec.add_assoc,store,Held,readyPath,readyTrace,ip,
    live,stk,mem,im,k6,k7,
    k8,ct,ev,len]
theorem okStep
    (e : Boundary r τ b s q l) (safe : Stable (owned τ s q) s.mem m)
    (h : StateAt b s 276 m v) :
    ∃ u, Single r b v (okTrace b s) u ∧
      StateAt b s 278 m u ∧ u.regs.rax = 0 := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨k6,k7,k8⟩ := held
  apply execute (xs:=okPath) e
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,instructions,sites,offsets,Cpu.setReg,Regs.set,
    Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
    Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,Flags.logic,Flags.sub,
    Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,fullMask,word,
    BitVec.add_assoc,store,Held,okPath,okTrace,ip,
    live,stk,mem,im,k6,k7,
    k8]

end Libp2p.ShellFlush.X86_64.MacOS
