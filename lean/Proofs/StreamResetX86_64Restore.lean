import Proofs.StreamResetX86_64Resume
import Proofs.StreamResetTrailer
namespace Libp2p.StreamReset.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 1750000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}

theorem finish (e : Boundary r b s q) (a : ReadyAt b s t q []) :
    ∃ f, Segment r b t (exitPath b s q) f ∧ Preserved s f ∧ f.regs.rax = 0#64 ∧
      f.mem = finishState write s.regs.rdi q t.mem ∧ Footprint s f q := by
  have st := stable a.memory
  have im := loaded e st
  have s1 := st.word (p:=record s.regs.rdi q+96) (v:=-1) (fun _ h => .inr (stateField s e.valid 96 rfl (by decide) h))
  have s2 := s1.word (p:=record s.regs.rdi q+104) (v:=0) (fun _ h => .inr (stateField s e.valid 104 rfl (by decide) h))
  have s3 := s2.word (p:=record s.regs.rdi q+24) (v:=resetFlags q.flags) (fun _ h => .inr (stateField s e.valid 24 rfl (by decide) h))
  have im1 := loaded e s1
  have im2 := loaded e s2
  have im3 := loaded e s3
  have flag := flagRead (laws e) e.valid a.atHead
  have readRet := s3.read (p := s.regs.rsp) (fun _ j z => (e.separate _ z).2.2.2.1 j)
  have can := e.canonicalRet
  simp only [ret] at can
  have sp : slot s + 24#64 = s.regs.rsp := BitVec.sub_add_cancel _ _
  have exit : canonical (b+62#64) = true := e.exitTarget
  have first : t.mem.readSize .q (record s.regs.rdi q+88#64) = 18446744073709551615#64 := a.atHead.2.1
  let path : List (Fin 25) := [5,6,7,16,17,18,19,20,21,22,23,24]
  simp [read,write,resetFlags] at flag readRet im1 im2 im3
  have proof : Located b t path ∧ trace t path = exitPath b s q ∧ Preserved s (roll t path) ∧
      (roll t path).regs.rax = 0#64 ∧ (roll t path).mem = finishState write s.regs.rdi q t.mem := by
    simp [path,exitPath,Preserved,roll,trace,Located,offsets,effect,effectWith,store,load,
      observationAt,instructions,sites,Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.writeView,BitVec.add_assoc,sp,a.stack,a.pc,a.live,a.state,im,readRet,ret,can,first,
      (show Value.trunc .d 0#64 = 0#64 by decide),a.stream,PeerEvict.X86_64.zeroCompare,im1,im2,im3,flag,finishState,write,resetFlags,Cpu.undefBit,Regs.get,exit]
    exact a.regs
  have run := proof.1.run e.code (by
    rw [proof.2.1]; simp [exitPath,permits,e.readReturn]
    exact ⟨(fieldRights e 88 rfl (by decide)).1,(fieldRights e 96 rfl (by decide)).2,
      (fieldRights e 104 rfl (by decide)).2,fieldRights e 24 rfl (by decide)⟩)
  obtain ⟨pres,x,m⟩ := proof.2.2
  exact ⟨_,proof.2.1 ▸ run,pres,x,m,by unfold Footprint; rw [m]; exact s3⟩

end Libp2p.StreamReset.X86_64
