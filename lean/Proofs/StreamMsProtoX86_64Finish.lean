import Proofs.StreamMsProtoX86_64Queue
namespace Libp2p.StreamMsProto.X86_64
open X86 hiding Region
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {m n : Mem} {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



theorem finish (e : Boundary r b s q) (h : Resume b s t q) :
    ∃ u, Segment r b t (endTrace b s) u ∧ Preserved s u ∧ u.regs.rax = status q ∧ u.mem = result b s q ∧ Footprint s u q := by
  obtain ⟨⟨live,kept⟩,sp,pc,val,mem,st⟩ := h
  have im := loaded e st
  have retEq := st.read (p := s.regs.rsp) (fun _ j z => (e.apart _ z).1 j)
  have can := e.canonicalRet
  unfold ret at can
  have pop : frame s + 216#64 = s.regs.rsp := BitVec.sub_add_cancel _ _
  let xs : List (Fin 24) := [22,23]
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

  obtain ⟨x,r1,fx,hx⟩ := first e
  obtain ⟨y,r2,hy⟩ := encoder e fx hx
  obtain ⟨z,r3,fz,hz⟩ := middle e hy
  obtain ⟨w,r4,hw⟩ := queue e fz hz
  obtain ⟨u,last,out⟩ := finish e hw
  exact ⟨u,⟨x,y,z,w,r1,r2,r3,r4,last⟩,out⟩

end Libp2p.StreamMsProto.X86_64
