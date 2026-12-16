import Proofs.StreamProposeX86_64Queue
namespace Libp2p.StreamPropose.X86_64
open X86 hiding Region
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {m n : Mem} {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



theorem finishGossip (e : Boundary r b s q) (side : q.proposals = 0) (h : Resume b s t q) :
    ∃ u, Segment r b t (resumeTrace b s) u ∧ Preserved s u ∧ u.regs.rax = status q ∧ u.mem = result b s q ∧ Footprint s u q := by
  obtain ⟨⟨live,kept⟩,sp,pc,val,mem,st⟩ := h
  rw [if_pos side] at pc
  have im := loaded e st
  have retEq := st.read (p := s.regs.rsp) (fun _ j z => (e.apart _ z).1 j)
  have can := e.canonicalRet
  unfold ret at can
  have pop : frame s + 72#64 = s.regs.rsp := BitVec.sub_add_cancel _ _
  let xs : List (Fin 26) := [17,24,25]
  have dest : canonical (b+119#64) = true := by simpa [BitVec.add_assoc] using e.resumePC
  have check : Located b t xs ∧ trace t xs = resumeTrace b s ∧ Preserved s (roll t xs) ∧
      (roll t xs).regs.rax = status q := by
    simp [Preserved,Kept,xs,roll,trace,Located,effect,plus,load,store,callEffect,branch,observationAt,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Cpu.undefBit,Value.writeView,BitVec.add_assoc,ShellSize.X86_64.trunc_quad,resumeTrace,ret,
      live,pc,sp,im,pop,retEq,can,val,e.resumePC,dest]
    exact kept
  obtain ⟨loc,tr,abi,value⟩ := check
  have run := loc.run e.code (by rw [tr]; simp [resumeTrace,permits,e.readReturn])
  exact ⟨_,tr ▸ run,abi,value,by simpa [roll,xs,effect,Cpu.setRipChecked,Cpu.setRip,Cpu.setFlags,Cpu.setReg,pc,BitVec.add_assoc,dest] using mem,by simpa [Footprint,roll,xs,effect,Cpu.setRipChecked,Cpu.setRip,Cpu.setFlags,Cpu.setReg,pc,BitVec.add_assoc,dest] using st⟩

theorem finishApp (e : Boundary r b s q) (side : q.proposals ≠ 0) (h : Resume b s t q) :
    ∃ u, Segment r b t (endTrace b s) u ∧ Preserved s u ∧ u.regs.rax = status q ∧ u.mem = result b s q ∧ Footprint s u q := by
  obtain ⟨⟨live,kept⟩,sp,pc,val,mem,st⟩ := h
  rw [if_neg side] at pc
  have im := loaded e st
  have retEq := st.read (p := s.regs.rsp) (fun _ j z => (e.apart _ z).1 j)
  have can := e.canonicalRet
  unfold ret at can
  have pop : frame s + 72#64 = s.regs.rsp := BitVec.sub_add_cancel _ _
  let xs : List (Fin 26) := [24,25]
  have check : Located b t xs ∧ trace t xs = endTrace b s ∧ Preserved s (roll t xs) ∧
      (roll t xs).regs.rax = status q := by
    simp [Preserved,Kept,xs,roll,trace,Located,effect,plus,load,store,callEffect,branch,observationAt,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Cpu.undefBit,Value.writeView,BitVec.add_assoc,ShellSize.X86_64.trunc_quad,endTrace,ret,
      live,pc,sp,im,pop,retEq,can,val]
    exact kept
  obtain ⟨loc,tr,abi,value⟩ := check
  have run := loc.run e.code (by rw [tr]; simp [endTrace,permits,e.readReturn])
  exact ⟨_,tr ▸ run,abi,value,mem,st⟩

theorem verified (e : Boundary r b s q) :
    ∃ u, Run r b s u q ∧ Preserved s u ∧ u.regs.rax = status q ∧ u.mem = result b s q ∧ Footprint s u q := by

  unfold Run
  split
  · rename_i side
    obtain ⟨x,r1,fx,hx⟩ := first e side
    obtain ⟨y,r2,hy⟩ := encoder e side fx hx
    obtain ⟨z,r3,fz,hz⟩ := middle e hy
    obtain ⟨w,r4,hw⟩ := gossipCall e side fz hz
    obtain ⟨u,last,out⟩ := finishGossip e side hw
    exact ⟨u,⟨x,y,z,w,r1,r2,r3,r4,last⟩,out⟩
  · rename_i side
    obtain ⟨z,r1,fz,hz⟩ := appFirst e side
    obtain ⟨w,r2,hw⟩ := appCall e side fz hz
    obtain ⟨u,last,out⟩ := finishApp e side hw
    exact ⟨u,⟨z,w,r1,r2,last⟩,out⟩

end Libp2p.StreamPropose.X86_64
