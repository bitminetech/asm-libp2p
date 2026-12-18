import Proofs.ShellListenX86_64WindowsStart
namespace Libp2p.ShellListen.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {q : Request}


theorem chooseFamily (e : Boundary r b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 69 m v) (c : cursor s q v) :
    ∃ u, Single r b v (familyTestTrace b s ++ (if q.address.family = 6 then ipv6Trace b s else [])) u ∧
      StateAt b s 86 m u ∧ cursor s q u ∧ u.regs.rdi = family .windows q := by
  obtain ⟨x,step,atNext,cur,fam⟩ := familyTestStep e safe h c
  by_cases v6 : q.address.family = 6
  · rw [if_pos v6] at atNext ⊢
    obtain ⟨u,path,uh,uc,dom⟩ := ipv6Step e safe atNext cur
    exact ⟨u,singleAppend step path,uh,uc,by rw [dom,family,v6];rfl⟩
  · rw [if_neg v6] at atNext ⊢
    rw [List.append_nil]
    exact ⟨x,step,atNext,cur,by rw [fam,family,ShellSockaddr.nativeFamily,if_neg (fun h => v6 (beq_iff_eq.mp h))];rfl⟩

theorem keepSocketStep
    (e : Boundary r b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 114 m v) (c : cursor s q v) (fd : Word) (val : v.regs.rax = fd)
    (domain : v.regs.r13 = family .windows q) :
    ∃ u, Single r b v (keepSocketTrace b s) u ∧
      StateAt b s 117 m u ∧ cursor s q u ∧ u.regs.r14 = fd ∧ u.regs.r13 = family .windows q := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv⟩ := c
  obtain ⟨k6,k7,k8⟩ := held
  apply execute (xs:=keepSocketPath) e
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,readSite,writeSite,instructions,sites,offsets,
    Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
    Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,
    Flags.logic,Flags.sub,Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,
    fullMask,word,BitVec.add_assoc,store,Held,keepSocketPath,
    keepSocketTrace,ip,live,stk,mem,im,
    k6,k7,k8,val,domain,ct,
    ev,nv]
theorem v6TestStep
    (e : Boundary r b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 165 m v) (c : cursor s q v) (fd : Word) (val : v.regs.r14 = fd)
    (domain : v.regs.r13 = family .windows q) :
    ∃ u, Single r b v (v6TestTrace b s) u ∧
      StateAt b s (if q.address.family = 6 then 171 else 219) m u ∧ cursor s q u ∧ u.regs.r14 = fd := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv⟩ := c
  obtain ⟨k6,k7,k8⟩ := held
  have ok47 : canonical (b+219#64) = true := e.targets 219 (by decide)
  apply execute (xs:=v6TestPath) e
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,readSite,writeSite,instructions,sites,offsets,
    Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
    Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,
    Flags.logic,Flags.sub,Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,
    fullMask,word,BitVec.add_assoc,store,Held,v6TestPath,
    v6TestTrace,ip,live,stk,mem,im,
    k6,k7,k8,val,domain,ct,
    ev,nv,ok47]
  all_goals rcases e.valid.family with f|f <;> simp [f,family,ShellSockaddr.nativeFamily,Cpu.setRipChecked,Cpu.setRip,Flags.subCF,ok47]
  all_goals simp [stk,ct,ev,nv,val,k8]
  all_goals exact k8

end Libp2p.ShellListen.X86_64.Windows
