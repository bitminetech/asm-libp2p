import Proofs.ShellDropX86_64WindowsTake
namespace Libp2p.ShellDrop.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem} {l : Lease} {q : Request}
open ShellConnEvent

theorem stableFinal (e : Boundary r b s l q) (endMem : FinalMemory s q m) :
    Stable (owned s q) s.mem m :=
  fun p hp => (endMem p (fun hit => hp (.inl hit))).trans (resultOK e p hp)

theorem deny (e : Boundary r b s l q)
    (ip : v.rip = b+100) (alive : v.ms = none) (held : Kept s v)
    (stk : v.regs.rsp = frame s) (endMem : FinalMemory s q v.mem)
    :
    ∃ t, Single r b v (denyTrace b s) t ∧ Preserved s t ∧
      t.regs.rax = 1 ∧ t.mem = v.mem := by
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8⟩ := held
  have im := loaded e (stableFinal e endMem)
  have ra := retStable e (stableFinal e endMem)
  have can := e.canonicalRet
  have rr := e.retR
  simp [entry,events,errorPtr,frame,api,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,ret,link] at ip stk ra can rr
  apply execute e (xs:=denyPath)
  simp [Preserved,Kept,denyPath,denyTrace,Located,trace,roll,effect,Kept,permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,
      Value.isZero,Cpu.undefBit,Value.writeView,entry,events,errorPtr,frame,api,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,ret,link,(show Value.trunc .d 32#64 = 32#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),(show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 3#64 = 3#64 by decide),(show Value.trunc .d 6#64 = 6#64 by decide),
    im,alive,k0,k1,k2,k3,k4,k5,k6,k7,k8,ip,stk,ra,can,rr]

theorem done (e : Boundary r b s l q)
    (ip : v.rip = b+96) (alive : v.ms = none) (held : Kept s v)
    (stk : v.regs.rsp = frame s) (endMem : FinalMemory s q v.mem)
    :
    ∃ t, Single r b v (doneTrace b s) t ∧ Preserved s t ∧
      t.regs.rax = 0 ∧ t.mem = v.mem := by
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8⟩ := held
  have im := loaded e (stableFinal e endMem)
  have ra := retStable e (stableFinal e endMem)
  have can := e.canonicalRet
  have rr := e.retR
  have jmp : canonical (b+105#64) = true := e.targets 105 (by decide)
  simp [entry,events,errorPtr,frame,api,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,ret,link] at ip stk ra can rr
  apply execute e (xs:=donePath)
  simp [Preserved,Kept,donePath,doneTrace,Located,trace,roll,effect,Kept,permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,
      Value.isZero,Cpu.undefBit,Value.writeView,entry,events,errorPtr,frame,api,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,ret,link,(show Value.trunc .d 32#64 = 32#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),(show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 3#64 = 3#64 by decide),(show Value.trunc .d 6#64 = 6#64 by decide),
    im,alive,k0,k1,k2,k3,k4,k5,k6,k7,k8,jmp,ip,stk,ra,can,rr]

end Libp2p.ShellDrop.X86_64.Windows
