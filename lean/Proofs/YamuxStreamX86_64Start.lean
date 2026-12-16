import Proofs.YamuxStreamX86_64Memory
namespace Libp2p.YamuxStream.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)


def Held (s u : Cpu) := Kept s u

theorem firstCall (e : Boundary r b s q) :
    ∃ u, Part r b s q firstPath s u ∧ Held s u ∧
      AtCall s u (b-976) (b+69) (ptr s) (frame s+24) (initial b s q) ∧ out u = out s := by
  have i1 := localImage e (low s)
  have i2 := localImage e (two s)
  have i3 := localImage e (savedAll s)
  have w0 := (e.stack 0 (by decide)).2
  have w1 := (e.stack 8 (by decide)).2
  have w2 := (e.stack 16 (by decide)).2
  have w3 := e.linkW
  have l0 := localImage e (pre1 s q)
  have sw0 := (e.stack 48 (by decide)).2
  have l1 := localImage e (pre2 s q)
  have sw1 := (e.stack 24 (by decide)).2
  have l2 := localImage e (pre3 s q)
  have sw2 := (e.stack 32 (by decide)).2
  have l3 := localImage e (pre4 s q)
  have sw3 := (e.stack 40 (by decide)).2

  obtain ⟨lo,hi⟩ := ownerRange e.valid
  have counted := readFixed e ((conn q).toNat+1520) (by omega) (pre1 s q)
  have rights := (e.stateRights ((conn q).toNat+1520) (fixed e.valid (by omega))).1
  have caEq : ptr s+word ((conn q).toNat+1520) = ptr s+conn q+1520 := by
    simp [word,BitVec.ofNat_add,BitVec.add_assoc]
  rw [caEq] at counted rights
  have live := counted.trans e.fields.head
  have ar0 : read (saved s) (arg s) = conn q := by
    refine Eq.trans ((savedAll s).read ?_) e.fields.connection
    intro u hu d
    apply (e.separate _ (.inl (.inl d))).2.1
    exact sub (n:=8) 0 (by decide) (by simpa [word] using hu)
  have ra0 := e.flagsR
  have ar1 : read (queried s q) (arg s+8) = q.stream.wire := by
    refine Eq.trans ((pre2 s q).read ?_) e.fields.id
    intro u hu d
    apply (e.separate _ (.inl (.inl d))).2.1
    exact sub (n:=8) 8 (by decide) (by simpa [word] using hu)
  have ra1 := e.timeR
  have ar2 : read (ticket s q) (arg s+16) = q.side := by
    refine Eq.trans ((pre3 s q).read ?_) e.fields.side
    intro u hu d
    apply (e.separate _ (.inl (.inl d))).2.1
    exact sub (n:=8) 16 (by decide) (by simpa [word] using hu)
  have ra2 := e.localR
  have ca := e.cFind
  simp [BitVec.sub_eq_add_neg] at ca
  have addComm : conn q + (s.regs.rdi+1520#64) = s.regs.rdi+(conn q+1520#64) := by bv_omega
  have addBase : conn q + s.regs.rdi = s.regs.rdi + conn q := BitVec.add_comm _ _
  have retLink := stored (prepared s q) (link s) (b+69)
  simp [prepared,connected,queried,ticket,saved,pair,frame,ptr,arg,out,word,link,read,write,BitVec.add_assoc] at i1 i2 i3 w0 w1 w2 w3 l0 sw0 l1 sw1 l2 sw2 l3 sw3 ar0 ra0 ar1 ra1 ar2 ra2 live rights retLink
  have test : Located b s firstPath ∧
      trace s firstPath = firstPath.map (event b s q) ∧
      (∀ o ∈ firstPath.map (event b s q), permits r o) ∧
      Held s (roll s firstPath) ∧ (roll s firstPath).rip = b-976 ∧
      (roll s firstPath).ms = none ∧ (roll s firstPath).regs.rsp = link s ∧
      ret (roll s firstPath) = b+69 ∧ ptr (roll s firstPath) = ptr s ∧
      arg (roll s firstPath) = frame s+24 ∧ (roll s firstPath).mem = initial b s q ∧
      out (roll s firstPath) = out s := by
    simp [firstPath,Held,initial,prepared,connected,queried,ticket,saved,pair,frame,ptr,arg,out,word,link,read,write,BitVec.add_assoc,ca,addComm,addBase,i1,i2,i3,w0,w1,w2,w3,l0,sw0,l1,sw1,l2,sw2,l3,sw3,ar0,ra0,ar1,ra1,ar2,ra2,live,rights,retLink,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad]
    all_goals try simp [BitVec.sub_eq_add_neg,ca]
  obtain ⟨loc,tr,ok,h,pc,run,sp,back,p,src,mem,o⟩ := test
  refine ⟨_,?_,h,⟨pc,run,sp,back,p,src,mem⟩,o⟩
  unfold Part
  rw [← tr]
  exact loc.run e.code (tr.symm ▸ ok)

end Libp2p.YamuxStream.X86_64
