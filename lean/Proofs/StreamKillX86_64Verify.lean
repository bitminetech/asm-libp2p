import Proofs.StreamFreeX86_64Equal
import Proofs.StreamKillX86_64Pending
namespace Libp2p.StreamKill.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 660000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


theorem restore (e : Boundary r b s q) (pc : t.rip = b+169) (live : t.ms = none)
    (sp : t.regs.rsp = s.regs.rsp-8) (kept : Kept s t)
    (st : Stable (owned s q) s.mem t.mem) (status : t.regs.rax = 0) :
    ∃ u, Segment r b t (exitPath b s) u ∧ Preserved s u ∧ u.regs.rax = 0 ∧ u.mem = t.mem := by
  have im := loaded e st
  have can := e.canonicalRet
  have rr := st.read (p:=s.regs.rsp) (fun _ h z => (e.separate _ z).2.2 h)
  let tail : List (Fin 46) := [44,45]
  simp only [ret] at can
  have proof : Located b t tail ∧ trace t tail = exitPath b s ∧ Preserved s (roll t tail) ∧
      (roll t tail).regs.rax = 0 ∧ (roll t tail).mem = t.mem := by
    simp [tail,exitPath,Preserved,roll,trace,Located,offsets,effect,observationAt,instructions,sites,
      Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,Value.writeView,BitVec.add_assoc,sp,pc,live,im,rr,ret,can,status,BitVec.sub_add_cancel,
      (show s.regs.rsp-8#64+16#64 = s.regs.rsp+8#64 by bv_omega)]
    exact kept
  have run := proof.1.run e.code (by rw [proof.2.1];simp [exitPath,permits,e.retR])
  rw [proof.2.1] at run
  exact ⟨_,run,proof.2.2⟩

theorem verified (e : Boundary r b s q) :
    ∃ t, Run r b s t q ∧ Preserved s t ∧ t.regs.rax = 0 ∧ t.mem = result b s q ∧ Footprint s t q := by
  let u := roll s (path q)
  obtain ⟨loc,tr,ok,pc,live,p,a,sp,mem,kept⟩ := check e
  have enter := loc.run e.code (tr.symm ▸ ok)
  rw [tr] at enter
  have call := e.freeEntry u pc live p a sp mem
  obtain ⟨v,run,abi,⟨status,out⟩,foot⟩ := StreamFree.X86_64.verified call
  have st := guardFrame e sp p mem foot
  have back : StreamFree.X86_64.ret u = b+169 := by
    unfold StreamFree.X86_64.ret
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
  obtain ⟨t,exit,pr,z,m⟩ := restore e (abi.2.1.trans back) abi.2.2.2 stack regs st status
  refine ⟨t,⟨u,v,enter,call,run,exit⟩,pr,z,m.trans (out.trans ?_),?_⟩
  · change u.regs.rdi = s.regs.rdi at p
    change u.mem = linked b s q at mem
    change u.regs.rsp = frame s at sp
    change u.regs.rsi = s.regs.rsi at a
    unfold result StreamFree.X86_64.result StreamFree.X86_64.spills StreamFree.X86_64.marshal
      StreamFree.X86_64.saved StreamFree.X86_64.link StreamFree.X86_64.frame
      StreamFree.X86_64.ptr StreamFree.X86_64.arg
    rw [p,a,mem,sp]
    rfl
  · unfold Footprint; rw [m]; exact st

end Libp2p.StreamKill.X86_64
