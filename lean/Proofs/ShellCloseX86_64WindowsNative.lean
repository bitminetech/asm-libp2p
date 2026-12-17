import Proofs.ShellCloseX86_64WindowsSend
namespace Libp2p.ShellClose.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {p d fd : Word} {count : Nat} {old : Mem}

theorem ready (e : Boundary r b s) (_g : Good s old m)
    (live : fd ≠ noneSocket) (h : AtClose b s m count p d fd u) :
    CloseReady r b fd u := by
  obtain ⟨ip,alive,_,stk,mem,desc,back⟩ := h
  have lo := e.stackExtent
  have al := e.stackAlignment
  have hi := e.retSlot
  have pos : (link s).toNat = s.regs.rsp.toNat - 80 := by
    have step : link s = s.regs.rsp - 80 := by simp [link,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rw [step,BitVec.toNat_sub_of_le (by rw [BitVec.le_def];change 80 ≤ _; omega)]
    rfl
  refine ⟨live,ip,alive,desc,by rw [stk,pos];omega,
    by rw [ip];exact e.apiCode,back,by rw [stk];exact e.linkR,by rw [stk,pos];omega,?_⟩
  rw [stk,show link s+8 = frame s by simp [link,BitVec.sub_eq_add_neg,BitVec.add_assoc]]
  exact e.home

theorem completed (g : Good s old m) (h : AtClose b s m count p d fd u) (reply : Reply u v) :
    StateAt b s 108 v.mem v ∧ Good s old v.mem ∧ Cached s v.mem p (word count) d := by
  obtain ⟨ip,_,held,stk,mem,_,back⟩ := h
  refine ⟨⟨?_,reply.live,?_,combine held reply.keep,rfl⟩,?_⟩
  · exact reply.resume.trans back
  · rw [reply.stack,stk];simp [link,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · have g1 := g.stashOK p (word count) d
    have c1 := caching s m p (word count) d
    have pr := pushOK s (stash s m p (word count) d) (resume b)
    have diff : Stable (Region (link s) 40) u.mem v.mem := by
      intro a ha
      apply reply.home
      rw [stk]
      rintro ⟨j,hj,rfl⟩
      exact ha (slice (k:=8) (n:=32) (by decide) ⟨j,hj,rfl⟩)
    rw [mem] at diff
    have both := thenWrite pr diff
    exact ⟨g1.homeOK both,c1.homeOK both⟩

theorem reload (e : Boundary r b s) (g : Good s old m)
    (state : StateAt b s 108 m v) (cache : Cached s m p (word count) d) :
    ∃ u, Single r b v (reloadTrace b s) u ∧ StateAt b s 123 m u ∧ cursor count p d u := by
  obtain ⟨ip,live,stk,held,mem⟩ := state
  obtain ⟨ptr,num,inc⟩ := cache
  have im := loaded e g.stable
  have rd0 := (e.scratch 40 (by decide)).1
  have rd1 := (e.scratch 48 (by decide)).1
  have rd2 := (e.scratch 56 (by decide)).1
  simp [word] at ptr num inc rd0 rd1 rd2
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8⟩ := held
  apply execute (xs:=reloadPath) e
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,instructions,sites,offsets,Cpu.setReg,Regs.set,
    Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
    Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,Flags.logic,Flags.sub,
    Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,fullMask,word,
    BitVec.add_assoc,store,noneSocket,reloadPath,reloadTrace,ip,
    live,stk,mem,ptr,num,inc,
    im,k0,k1,k2,k3,k4,
    k5,k6,k7,k8,rd0,rd1,
    rd2]

end Libp2p.ShellClose.X86_64.Windows
