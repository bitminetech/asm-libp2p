import Proofs.ShellUdpReadX86_64WindowsStart
namespace Libp2p.ShellUdpRead.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {q : Request}


variable {p : Request} {dest : Word}
def prepared (s : Cpu) (m : Mem) := store m (desc s+128) 128

theorem prepareStep
    (e : Boundary r b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 55 m v) (c : cursor s q v)
    (hdr : Header s p m) :
    ∃ u, Single r b v (prepareTrace b s) u ∧
      StateAt b s 78 (prepared s m) u ∧ cursor s q u ∧ u.regs.r14 = events s + word p.cursor := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv,dv⟩ := c
  obtain ⟨k6,k7,k8⟩ := held
  have w := (e.scratch 176 (by decide)).2
  simp [word] at w
  have r8 := e.header 8 (by decide)
  have r16 := e.header 16 (by decide)
  obtain ⟨_,lo,hi⟩ := hdr
  simp [word] at r8 r16 lo hi
  apply execute (xs:=preparePath) e
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,readSite,writeSite,instructions,sites,offsets,
    Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
    Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,
    Flags.logic,Flags.sub,Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,
    fullMask,word,BitVec.add_assoc,store,Held,preparePath,
    prepareTrace,ip,live,stk,mem,im,
    k6,k7,k8,ct,ev,nv,
    dv,w,Request.cursor,BitVec.ofNat_add,desc,prepared,
    r8,r16,lo,hi,Flags.add]
  ac_rfl

def outgoing (s : Cpu) (m : Mem) (back : Word) :=
  store m (link s) back

def args (s : Cpu) (m : Mem) :=
  store (store m (frame s+32) (desc s)) (frame s+40) (desc s+128)

theorem receiveStep (e : Boundary r b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 78 m v) (c : cursor s q v)
    (ptr : v.regs.r14 = dest) :
    ∃ u, Single r b v (receiveTrace b s) u ∧
      u.rip = api b ∧ u.ms = none ∧ Held s u ∧ u.regs.rsp = link s ∧
      ret u = resume b ∧
      cursor s q u ∧ u.regs.r14 = dest ∧ u.mem = outgoing s (args s m) (resume b) ∧
      u.regs.rcx = q.socket ∧
      u.regs.rdx = dest+64 ∧
      u.regs.r8 = 2048 ∧
      u.regs.r9 = 0 := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨ct,ev,nv,dv⟩ := c
  have im := loaded e safe
  obtain ⟨k6,k7,k8⟩ := held
  have target := e.apiTarget
  simp [api] at target
  have push := e.linkW
  simp [link,BitVec.sub_eq_add_neg] at push
  have w32 := (e.scratch 32 (by decide)).2
  have w40 := (e.scratch 40 (by decide)).2
  simp [word] at w32 w40

  have s1 := safe.word (v:=desc s) (fun x h => Or.inl (stackSlot s 32 (by decide) x h))
  have s2 := s1.word (v:=desc s+128) (fun x h => Or.inl (stackSlot s 40 (by decide) x h))
  have m1 := loaded e s1
  have m2 := loaded e s2
  simp [word,desc,BitVec.add_assoc] at m1 m2
  apply execute (xs:=receivePath) e
  simp only [cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,readSite,writeSite,instructions,sites,offsets,
    Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
    Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,
    Flags.logic,Flags.sub,Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,
    fullMask,word,BitVec.add_assoc,store,Held,receivePath,
    receiveTrace,args,outgoing,ct,ev,nv,
    dv,ip,live,stk,mem,im,
    resume,api,ptr,desc,BitVec.sub_eq_add_neg,k6,
    k7,k8,target,link,ret,readStored,
    push,w32,w40,m1,m2]

end Libp2p.ShellUdpRead.X86_64.Windows
