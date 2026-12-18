import Proofs.ShellAcceptPendingX86_64WindowsLeave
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

theorem roomWord (q : Request) (valid : Valid q) :
    (word q.extent - word q.offset - word q.count).toNat = q.room := by
  have lim := valid.limit
  have enough := valid.bounded
  unfold Request.room Request.cursor
  unfold Request.cursor at enough
  rw [BitVec.toNat_sub_of_le,BitVec.toNat_sub_of_le] <;>
    simp only [BitVec.le_def,word,BitVec.toNat_ofNat,BitVec.toNat_sub] <;> omega

def cursor (s : Cpu) (q : Request) (v : Cpu) :=
  v.regs.rbx = context s ∧ v.regs.rbp = events s ∧
  v.regs.r12 = q.listener

def Header (s : Cpu) (p : Request) (m : Mem) :=
  m.readSize .q (events s) = word p.extent ∧
  m.readSize .q (events s+8) = word p.offset ∧
  m.readSize .q (events s+16) = word p.count

theorem roomCheck (q : Request) (valid : Valid q) :
    ((word q.extent - word q.offset - word q.count).toNat < 56 ↔ q.room < 56) ∧
    (56 ≤ (word q.extent - word q.offset - word q.count).toNat ↔ 56 ≤ q.room) := by
  simp only [roomWord q valid,iff_self,and_self]

theorem indexStep
    (e : Boundary r b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 23 m v)
    (ct : v.regs.rbx = context s)
    (ev : v.regs.rbp = events s)
    (arg : v.regs.rdx = indexPtr s) :
    ∃ u, Single r b v (indexTrace b s) u ∧
      StateAt b s 26 m u ∧ cursor s q u := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨k6,k7,k8⟩ := held
  have index := (e.readIndex)
  have iv : m.readSize .q (indexPtr s) = q.listener :=
    (fixed safe (fun _ hit own => e.indexFree _ own hit)).trans e.index
  apply execute (xs:=indexPath) e
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,readSite,writeSite,instructions,sites,offsets,
    Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
    Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,
    Flags.logic,Flags.sub,Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,
    fullMask,word,BitVec.add_assoc,store,Held,indexPath,
    indexTrace,ip,live,stk,mem,im,
    k6,k7,k8,ct,ev,arg,
    index,iv]
variable {p : Request}

theorem roomStep
    (e : Boundary r b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 26 m v) (c : cursor s q v)
    (valid : Valid p) (hdr : Header s p m) :
    ∃ u, Single r b v (roomTrace b s) u ∧
      StateAt b s (if p.room < 56 then 275 else 48) m u ∧ cursor s q u := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv⟩ := c
  obtain ⟨k6,k7,k8⟩ := held
  obtain ⟨val0,val8,val16⟩ := hdr
  have rd0 := (e.header 0 (by decide))
  have rd8 := (e.header 8 (by decide))
  have rd16 := (e.header 16 (by decide))
  obtain ⟨small,large⟩ := roomCheck p valid
  simp [word] at small large rd0 val0 rd8 val8 rd16 val16
  have ok58 : canonical (b+275#64) = true := e.targets 275 (by decide)
  apply execute (xs:=roomPath) e
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,readSite,writeSite,instructions,sites,offsets,
    Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
    Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,
    Flags.logic,Flags.sub,Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,
    fullMask,word,BitVec.add_assoc,store,Held,roomPath,
    roomTrace,ip,live,stk,mem,im,
    k6,k7,k8,ct,ev,nv,
    ok58,rd0,val0,rd8,val8,rd16,
    val16,Flags.subCF,small,large,Nat.not_le]
  all_goals by_cases cond : p.room < 56 <;> simp [cond,word,BitVec.add_assoc,Cpu.setRipChecked,Cpu.setRip,ip,live,stk,mem,im,k6,k7,k8,ct,ev,nv,ok58,rd0,val0,rd8,val8,rd16,val16,Flags.subCF,small,large,Nat.not_le]
theorem okStep
    (e : Boundary r b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 275 m v) :
    ∃ u, Single r b v (okTrace b s) u ∧
      StateAt b s 277 m u ∧ u.regs.rax = 0 := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨k6,k7,k8⟩ := held
  apply execute (xs:=okPath) e
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,readSite,writeSite,instructions,sites,offsets,
    Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
    Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,
    Flags.logic,Flags.sub,Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,
    fullMask,word,BitVec.add_assoc,store,Held,okPath,
    okTrace,ip,live,stk,mem,im,
    k6,k7,k8]

end Libp2p.ShellAcceptPending.X86_64.Windows
