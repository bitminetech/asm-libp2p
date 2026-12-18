import Proofs.ShellUdpReadX86_64MacOSLeave
namespace Libp2p.ShellUdpRead.X86_64.MacOS
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {τ : Word} {q : Request}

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
  v.regs.r12 = word q.index ∧ v.regs.r13 = q.socket

def Header (s : Cpu) (p : Request) (m : Mem) :=
  m.readSize .q (events s) = word p.extent ∧
  m.readSize .q (events s+8) = word p.offset ∧
  m.readSize .q (events s+16) = word p.count

theorem roomCheck (q : Request) (valid : Valid q) :
    ((word q.extent - word q.offset - word q.count).toNat < 2112 ↔ q.room < 2112) ∧
    (2112 ≤ (word q.extent - word q.offset - word q.count).toNat ↔ 2112 ≤ q.room) := by
  simp only [roomWord q valid,iff_self,and_self]

theorem indexStep
    (e : Boundary r τ b s q) (safe : Stable (owned τ s q) s.mem m)
    (h : StateAt b s 23 m v)
    (ct : v.regs.rbx = context s)
    (ev : v.regs.rbp = events s)
    (arg : v.regs.rdx = indexPtr s) :
    ∃ u, Single r b v (indexTrace b s q) u ∧
      StateAt b s 31 m u ∧ cursor s q u := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨k6,k7,k8⟩ := held
  have index := (e.readIndex)
  have read := (e.readSocket)
  have addr : socketPtr s q = context s+word (104+q.index*8) := by
    simp only [socketPtr,word,BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.add_assoc]
    rfl
  have slot := e.valid.slot
  have iv : m.readSize .q (indexPtr s) = word q.index :=
    (fixed safe (fun _ hit own => (e.distinct _ own).1 hit)).trans e.index
  have fd : m.readSize .q (socketPtr s q) = q.socket := by
    rw [fixed safe, e.socket]
    intro x hit own
    rw [addr] at hit
    exact (e.distinct _ own).2 (slice (by omega : 104+q.index*8+8 ≤ 136) hit)
  have socket : socketPtr s q = context s+word q.index*8+104 := by
    unfold socketPtr; ac_rfl
  rw [socket] at read fd
  simp [word,BitVec.add_assoc] at read fd iv socket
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
    read,index,iv,fd,socket]
variable {p : Request}

theorem roomStep
    (e : Boundary r τ b s q) (safe : Stable (owned τ s q) s.mem m)
    (h : StateAt b s 31 m v) (c : cursor s q v)
    (valid : Valid p) (hdr : Header s p m) :
    ∃ u, Single r b v (roomTrace b s) u ∧
      StateAt b s (if p.room < 2112 then 187 else 55) m u ∧ cursor s q u := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv,dv⟩ := c
  obtain ⟨k6,k7,k8⟩ := held
  obtain ⟨val0,val8,val16⟩ := hdr
  have rd0 := (e.header 0 (by decide))
  have rd8 := (e.header 8 (by decide))
  have rd16 := (e.header 16 (by decide))
  obtain ⟨small,large⟩ := roomCheck p valid
  simp [word] at small large rd0 val0 rd8 val8 rd16 val16
  have ok44 : canonical (b+187#64) = true := e.targets 187 (by decide)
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
    dv,ok44,rd0,val0,rd8,val8,
    rd16,val16,Flags.subCF,small,large,Nat.not_le]
  all_goals by_cases cond : p.room < 2112 <;> simp [cond,word,BitVec.add_assoc,Cpu.setRipChecked,Cpu.setRip,ip,live,stk,mem,im,k6,k7,k8,ct,ev,nv,dv,ok44,rd0,val0,rd8,val8,rd16,val16,Flags.subCF,small,large,Nat.not_le]
theorem okStep
    (e : Boundary r τ b s q) (safe : Stable (owned τ s q) s.mem m)
    (h : StateAt b s 187 m v) :
    ∃ u, Single r b v (okTrace b s) u ∧
      StateAt b s 189 m u ∧ u.regs.rax = 0 := by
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

end Libp2p.ShellUdpRead.X86_64.MacOS
