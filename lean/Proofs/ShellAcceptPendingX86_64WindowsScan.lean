import Proofs.ShellAcceptPendingX86_64WindowsStart
namespace Libp2p.ShellAcceptPending.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {q : Request}


def position (s : Cpu) (q : Request) (j left : Nat) (v : Cpu) :=
  cursor s q v ∧ v.regs.r14 = events s + word q.cursor ∧
    v.regs.r13 = slotPtr s j ∧ v.regs.r15 = word left

theorem eqMinus (x : Word) : x-18446744073709551615#64 = 0#64 ↔ x = ShellAcceptOne.invalid := by
  rw [BitVec.sub_eq_iff_eq_add,BitVec.zero_add]
  rfl

theorem noneWord (x : Word) :
    x+1#64 = 0#64 ↔ x = ShellAcceptOne.invalid := by
  rw [← BitVec.eq_sub_iff_add_eq]
  rfl

theorem initStep
    (e : Boundary r b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 48 m v) (c : cursor s q v) (hdr : Header s q m) :
    ∃ u, Single r b v (initTrace b s) u ∧
      StateAt b s 72 m u ∧ cursor s q u ∧ u.regs.r14 = events s+word q.cursor ∧ u.regs.r13 = slotPtr s 0 ∧ u.regs.r15 = word 16 := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv⟩ := c
  obtain ⟨k6,k7,k8⟩ := held
  obtain ⟨_,off,cnt⟩ := hdr
  have rd8 := e.header 8 (by decide)
  have rd16 := e.header 16 (by decide)
  simp [word] at rd8 rd16 off cnt
  apply execute (xs:=initPath) e
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,readSite,writeSite,instructions,sites,offsets,
    Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
    Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,
    Flags.logic,Flags.sub,Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,
    fullMask,word,BitVec.add_assoc,store,Held,initPath,
    initTrace,ip,live,stk,mem,im,
    k6,k7,k8,ct,ev,nv,
    Request.cursor,slotPtr,BitVec.ofNat_add,rd8,rd16,off,
    cnt]
  all_goals try ac_rfl

variable {j left : Nat}

theorem slotRead (e : Boundary r b s q) (localMem : Stable (stack s) s.mem m) (hj : j < 16) :
    m.readSize .q (slotPtr s j) = q.slots j := by
  refine Eq.trans (fixed localMem ?_) (e.slots j hj)
  intro x hit loc
  exact e.distinct x (.inl loc) (slice (by omega : 136+8*j+8 ≤ 264) hit)
theorem testStep
    (e : Boundary r b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 72 m v) (pos : position s q j left v)
    (localMem : Stable (stack s) s.mem m) (hj : j < 16) :
    ∃ u, Single r b v (testTrace b s (slotPtr s j)) u ∧
      StateAt b s (if q.slots j = ShellAcceptOne.invalid then 97 else 82) m u ∧ position s q j left u := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨⟨ct,ev,nv⟩,ptr,slot,remaining⟩ := pos
  have im := loaded e safe
  obtain ⟨k6,k7,k8⟩ := held
  have rd := ((e.table j hj).1)
  have val := slotRead e localMem hj
  have ok27 : canonical (b+97#64) = true := e.targets 97 (by decide)
  apply execute (xs:=testPath) e
  simp only [StateAt,cursor,position]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,readSite,writeSite,instructions,sites,offsets,
    Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
    Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,
    Flags.logic,Flags.sub,Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,
    fullMask,word,BitVec.add_assoc,store,Held,testPath,
    testTrace,ip,live,stk,mem,im,
    k6,k7,k8,ct,ev,nv,
    ptr,slot,remaining,ok27,rd,val,
    noneWord,eqMinus]
  all_goals by_cases cond : q.slots j = ShellAcceptOne.invalid <;> simp [cond,word,BitVec.add_assoc,Cpu.setRipChecked,Cpu.setRip,ip,live,stk,mem,im,k6,k7,k8,ct,ev,nv,ptr,slot,remaining,ok27,rd,val,noneWord,eqMinus]
theorem advanceStep
    (e : Boundary r b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 82 m v) (pos : position s q j (left+1) v) (limit : left < 16) :
    ∃ u, Single r b v (advanceTrace b s) u ∧
      StateAt b s (if left = 0 then 92 else 72) m u ∧ position s q (j+1) left u := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨⟨ct,ev,nv⟩,ptr,slot,remaining⟩ := pos
  have im := loaded e safe
  obtain ⟨k6,k7,k8⟩ := held

  have slotAdd : slotPtr s j + 8#64 = slotPtr s (j+1) := by
    unfold slotPtr
    rw [show 136+8*(j+1) = 136+8*j+8 by omega]
    simp only [word,BitVec.ofNat_add,BitVec.add_assoc]
  have remaining' : word (left+1)-1#64 = word left := by
    rw [word,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  have empty : word left = 0#64 ↔ left = 0 := by
    rw [← BitVec.toNat_inj]
    simp only [word,BitVec.toNat_ofNat]
    omega
  have ok20 : canonical (b+72#64) = true := e.targets 72 (by decide)
  apply execute (xs:=advancePath) e
  simp only [StateAt,cursor,position]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,readSite,writeSite,instructions,sites,offsets,
    Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
    Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,
    Flags.logic,Flags.sub,Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,
    fullMask,word,BitVec.add_assoc,store,Held,advancePath,
    advanceTrace,ip,live,stk,mem,im,
    k6,k7,k8,ct,ev,nv,
    ptr,slot,remaining,ok20,slotAdd,remaining',
    empty,BitVec.ofNat_add,BitVec.add_sub_cancel]
  all_goals by_cases cond : left = 0 <;> simp [cond,word,BitVec.add_assoc,Cpu.setRipChecked,Cpu.setRip,ip,live,stk,mem,im,k6,k7,k8,ct,ev,nv,ptr,slot,remaining,ok20,slotAdd,remaining',empty,BitVec.ofNat_add,BitVec.add_sub_cancel]
theorem fullStep
    (e : Boundary r b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 92 m v) :
    ∃ u, Single r b v (fullTrace b s) u ∧
      StateAt b s 275 m u := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨k6,k7,k8⟩ := held
  have ok58 : canonical (b+275#64) = true := e.targets 275 (by decide)
  apply execute (xs:=fullPath) e
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,readSite,writeSite,instructions,sites,offsets,
    Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
    Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,
    Flags.logic,Flags.sub,Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,
    fullMask,word,BitVec.add_assoc,store,Held,fullPath,
    fullTrace,ip,live,stk,mem,im,
    k6,k7,k8,ok58]

end Libp2p.ShellAcceptPending.X86_64.Windows
