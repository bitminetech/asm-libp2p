import Proofs.ShellAcceptPendingX86_64WindowsSave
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


theorem leave (e : Boundary r b s q) (h : StateAt b s 277 m v)
    (safe : Stable (owned s q) s.mem m) (backing : saved s m) :
    ∃ u, Single r b v (leaveTrace b s) u ∧ Preserved s u ∧ u.regs.rax = v.regs.rax ∧ u.mem = m := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨k6,k7,k8⟩ := held
  obtain ⟨s288,s280,s272,s264,s256,s248⟩ := backing
  have rd288 := (e.scratch 288 (by decide)).1
  have rd280 := (e.scratch 280 (by decide)).1
  have rd272 := (e.scratch 272 (by decide)).1
  have rd264 := (e.scratch 264 (by decide)).1
  have rd256 := (e.scratch 256 (by decide)).1
  have rd248 := (e.scratch 248 (by decide)).1
  have back := retStable e safe
  have can := e.canonicalRet
  unfold ret at can back
  simp [word,frame,link,desc,BitVec.add_assoc,BitVec.sub_eq_add_neg,context,events,store] at s288 s280 s272 s264 s256 s248 rd288 rd280 rd272 rd264 rd256 rd248 stk
  apply execute (xs:=leavePath) e
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,readSite,writeSite,instructions,sites,offsets,
    Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
    Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,
    Flags.logic,Flags.sub,Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,
    fullMask,word,BitVec.add_assoc,store,Held,leavePath,
    leaveTrace,ip,live,stk,mem,im,
    Preserved,frame,BitVec.sub_eq_add_neg,Kept,ret,back,
    can,e.retR,k6,k7,k8,s288,
    s280,s272,s264,s256,s248,rd288,
    rd280,rd272,rd264,rd256,rd248]

end Libp2p.ShellAcceptPending.X86_64.Windows
