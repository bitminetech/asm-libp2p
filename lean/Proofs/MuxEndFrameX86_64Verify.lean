import Proofs.StreamKillX86_64Equal
import Proofs.MuxEndFrameX86_64Pending
namespace Libp2p.MuxEndFrame.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


theorem restore (e : Boundary r b s q) (pc : t.rip = b+100) (live : t.ms = none)
    (sp : t.regs.rsp = s.regs.rsp-8) (kept : Kept s t)
    (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment r b t (exitPath b s) u ∧ Preserved s u ∧ u.regs.rax = 0 ∧ u.mem = t.mem := by
  have im := loaded e st
  have can := e.canonicalRet
  have rr := st.read (p:=s.regs.rsp) (fun _ h z => (e.separate _ z).2.2 h)
  let tail : List (Fin 25) := [22,23,24]
  simp only [ret] at can
  have proof : Located b t tail ∧ trace t tail = exitPath b s ∧ Preserved s (roll t tail) ∧
      (roll t tail).regs.rax = 0 ∧ (roll t tail).mem = t.mem := by
    simp [tail,exitPath,Preserved,roll,trace,Located,offsets,effect,observationAt,instructions,sites,
      Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,Value.writeView,BitVec.add_assoc,sp,pc,live,im,rr,ret,can,OnStreamClose.X86_64.zero,Cpu.undefBit,(show Value.trunc .d 0#64 = 0#64 by decide),BitVec.sub_add_cancel,
      (show s.regs.rsp-8#64+16#64 = s.regs.rsp+8#64 by bv_omega)]
    exact kept
  have run := proof.1.run e.code (by rw [proof.2.1];simp [exitPath,permits,e.retR])
  rw [proof.2.1] at run
  exact ⟨_,run,proof.2.2⟩

theorem afterFin (e : Boundary r b s q) (hf : finish q) (pc : t.rip = b+93) (live : t.ms = none)
    (sp : t.regs.rsp = s.regs.rsp-8) (kept : Kept s t)
    (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment r b t (resume b q ++ exitPath b s) u ∧ Preserved s u ∧ u.regs.rax = 0 ∧ u.mem = t.mem := by
  have im := loaded e st
  have can := e.canonicalRet
  have rr := st.read (p:=s.regs.rsp) (fun _ h z => (e.separate _ z).2.2 h)
  let tail : List (Fin 25) := [20,22,23,24]
  simp only [ret] at can
  have proof : Located b t tail ∧ trace t tail = resume b q ++ exitPath b s ∧ Preserved s (roll t tail) ∧
      (roll t tail).regs.rax = 0 ∧ (roll t tail).mem = t.mem := by
    simp [tail,resume,hf,exitPath,Preserved,roll,trace,Located,offsets,effect,observationAt,instructions,sites,
      Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRipChecked,(show canonical (b+100#64) = true from e.donePC),Cpu.setRip,Value.writeView,BitVec.add_assoc,sp,pc,live,im,rr,ret,can,OnStreamClose.X86_64.zero,Cpu.undefBit,(show Value.trunc .d 0#64 = 0#64 by decide),BitVec.sub_add_cancel,
      (show s.regs.rsp-8#64+16#64 = s.regs.rsp+8#64 by bv_omega)]
    exact kept
  have run := proof.1.run e.code (by rw [proof.2.1];simp [resume,hf,exitPath,permits,e.retR])
  rw [proof.2.1] at run
  exact ⟨_,run,proof.2.2⟩

theorem verified (e : Boundary r b s q) :
    ∃ t, Run r b s t q ∧ Preserved s t ∧ t.regs.rax = 0 ∧ t.mem = result b s q ∧ Footprint s t q := by
  let u := roll s (path q)
  obtain ⟨loc,tr,ok,pc,live,p,a,d,sp,mem,kept⟩ := check e
  have enter := loc.run e.code (tr.symm ▸ ok)
  rw [tr] at enter
  by_cases hit : matched q
  case neg =>
    rw [if_neg hit] at pc mem
    by_cases h : finish q
    case pos =>
      rw [if_pos h] at pc p a d mem
      rw [if_pos (Or.inr h : matched q ∨ finish q)] at sp
      have call := e.finEntry h u pc live p a d sp mem
      obtain ⟨v,run,abi,_,out,foot⟩ := StreamRemoteFin.X86_64.verified call
      have st := guardFin e h p a mem foot
      have back : StreamRemoteFin.X86_64.ret u = b+93 := by
        unfold StreamRemoteFin.X86_64.ret
        change u.mem = finLink b s q at mem
        change u.regs.rsp = frame s at sp
        rw [sp,mem]
        simp only [finLink,write,readStored]
      have stack : v.regs.rsp = s.regs.rsp-8 := abi.2.2.1.trans (by
        change u.regs.rsp = frame s at sp
        rw [sp,frame,BitVec.sub_add_cancel])
      have regs : Kept s v := by
        have mid : Kept s u := kept
        have fin := abi.1
        exact ⟨fin.1.trans mid.1,
          fin.2.1.trans mid.2.1,
          fin.2.2.1.trans mid.2.2.1,
          fin.2.2.2.1.trans mid.2.2.2.1,
          fin.2.2.2.2.1.trans mid.2.2.2.2.1,
          fin.2.2.2.2.2.1.trans mid.2.2.2.2.2.1,
          fin.2.2.2.2.2.2.1.trans mid.2.2.2.2.2.2.1,
          fin.2.2.2.2.2.2.2.1.trans mid.2.2.2.2.2.2.2.1,
          fin.2.2.2.2.2.2.2.2.1.trans mid.2.2.2.2.2.2.2.2.1,
          fin.2.2.2.2.2.2.2.2.2.1.trans mid.2.2.2.2.2.2.2.2.2.1,
          fin.2.2.2.2.2.2.2.2.2.2.trans mid.2.2.2.2.2.2.2.2.2.2⟩
      obtain ⟨t,exit,pr,z,m⟩ := afterFin e h (abi.2.1.trans back) abi.2.2.2 stack regs st
      refine ⟨t,⟨u,v,enter,by rw [if_neg hit,if_pos h]; exact ⟨call,run⟩,exit⟩,pr,z,m.trans (out.trans ?_),?_⟩
      · rw [result,if_neg hit,if_pos h]
        change u.regs.rdi = slot (ptr s) q at p
        change u.regs.rsi = actions s at a
        change u.mem = finLink b s q at mem
        unfold StreamRemoteFin.X86_64.result
        rw [p,a,mem]
        rfl
      · unfold Footprint; rw [m]; exact st
    rw [if_neg h] at pc mem
    simp only [hit,h,or_self,if_false] at sp
    have st : Stable (owned s q) s.mem u.mem := by rw [show u.mem = pending s q from mem]; exact changes e
    obtain ⟨t,ex,pr,z,m⟩ := restore e pc live sp kept st
    refine ⟨t,⟨u,u,enter,by rw [if_neg hit,if_neg h],by simpa [resume,h] using ex⟩,pr,z,m.trans ?_,?_⟩
    · rw [result,if_neg hit,if_neg h]; exact mem
    · unfold Footprint; rw [m]; exact st
  rw [if_pos hit] at pc mem
  rw [if_pos (Or.inl hit : matched q ∨ finish q)] at sp
  have nf : ¬finish q := fun h => hit.2 h.2.1
  rw [if_neg nf] at p a d
  have call := e.childEntry hit u pc live p a d sp mem
  obtain ⟨v,run,abi,_,out,foot⟩ := StreamKill.X86_64.verified call
  have st := guardFrame e hit sp p d mem foot
  have back : StreamKill.X86_64.ret u = b+100 := by
    unfold StreamKill.X86_64.ret
    change u.mem = linked b s q at mem
    change u.regs.rsp = frame s at sp
    rw [sp,mem]
    simp only [linked,write,readStored]
  have stack : v.regs.rsp = s.regs.rsp-8 := abi.2.2.1.trans (by
    change u.regs.rsp = frame s at sp
    rw [sp,frame,BitVec.sub_add_cancel])
  have regs : Kept s v := by
    have mid : Kept s u := kept
    have fin := abi.1
    exact ⟨fin.1.trans mid.1,
      fin.2.1.trans mid.2.1,
      fin.2.2.1.trans mid.2.2.1,
      fin.2.2.2.1.trans mid.2.2.2.1,
      fin.2.2.2.2.1.trans mid.2.2.2.2.1,
      fin.2.2.2.2.2.1.trans mid.2.2.2.2.2.1,
      fin.2.2.2.2.2.2.1.trans mid.2.2.2.2.2.2.1,
      fin.2.2.2.2.2.2.2.1.trans mid.2.2.2.2.2.2.2.1,
      fin.2.2.2.2.2.2.2.2.1.trans mid.2.2.2.2.2.2.2.2.1,
      fin.2.2.2.2.2.2.2.2.2.1.trans mid.2.2.2.2.2.2.2.2.2.1,
      fin.2.2.2.2.2.2.2.2.2.2.trans mid.2.2.2.2.2.2.2.2.2.2⟩
  obtain ⟨t,exit,pr,z,m⟩ := restore e (abi.2.1.trans back) abi.2.2.2 stack regs st
  refine ⟨t,⟨u,v,enter,by rw [if_pos hit]; exact ⟨call,run⟩,by simpa [resume,nf] using exit⟩,pr,z,m.trans (out.trans ?_),?_⟩
  · change u.regs.rdi = s.regs.rdi at p
    change u.mem = linked b s q at mem
    change u.regs.rsp = frame s at sp
    change u.regs.rsi = s.regs.rsi at a
    change u.regs.rdx = s.regs.rdx at d
    rw [result,if_pos hit]
    unfold StreamKill.X86_64.result StreamKill.X86_64.nested StreamKill.X86_64.linked
      StreamKill.X86_64.pending StreamKill.X86_64.frame StreamFree.X86_64.result
      StreamFree.X86_64.spills StreamFree.X86_64.marshal StreamFree.X86_64.saved
      StreamFree.X86_64.link StreamFree.X86_64.frame
    simp [Regs.get,nested,StreamFree.X86_64.ptr,StreamFree.X86_64.arg,StreamKill.X86_64.actions,
      Cpu.setReg,Regs.set,Value.writeView,mem,sp,p,a,d]
  · unfold Footprint; rw [m]; exact st

end Libp2p.MuxEndFrame.X86_64
