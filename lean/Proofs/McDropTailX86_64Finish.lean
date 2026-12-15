import Proofs.McDropTailX86_64Delete
namespace Libp2p.McDropTail.X86_64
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
    ∃ u, Segment r b t (lastTrace b s) u ∧ Preserved s u ∧ u.regs.rax = 0 ∧ u.mem = result b s q ∧ Footprint s u q := by
  obtain ⟨⟨live,kept⟩,sp,pc,status,mem,st⟩ := h
  have im := loaded e st
  have retEq := st.read (p := s.regs.rsp) (fun _ j z => (e.apart _ z).1 j)
  have can := e.canonicalRet
  unfold ret at can
  have pop : frame s + 56#64 = s.regs.rsp := BitVec.sub_add_cancel _ _
  let xs : List (Fin 21) := [19,20]
  have check : Located b t xs ∧ trace t xs = lastTrace b s ∧ Preserved s (roll t xs) ∧
      (roll t xs).regs.rax = 0 := by
    simp [Preserved,Kept,xs,roll,trace,Located,effect,load,store,callEffect,branch,observationAt,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Cpu.undefBit,Value.writeView,BitVec.add_assoc,ShellSize.X86_64.trunc_quad,lastTrace,ret,
      live,pc,sp,im,pop,retEq,can,status]
    exact kept
  obtain ⟨loc,tr,abi,value⟩ := check
  have run := loc.run e.code (by rw [tr]; simp [lastTrace,permits,e.readReturn])
  exact ⟨_,tr ▸ run,abi,value,mem,st⟩

theorem verified (e : Boundary r b s q) :
    ∃ u, Run r b s u q ∧ Preserved s u ∧ u.regs.rax = 0 ∧ u.mem = result b s q ∧ Footprint s u q := by
  by_cases h : q.used = 0
  · obtain ⟨v,run,hv⟩ := empty e h
    obtain ⟨u,last,out⟩ := finish e hv
    exact ⟨u,⟨v,by rw [if_pos h]; exact run,last⟩,out⟩
  obtain ⟨x,r1,hx⟩ := first e h
  obtain ⟨y,r2,hy⟩ := free e h hx
  obtain ⟨z,r3,hz⟩ := middle e h hy
  obtain ⟨v,r4,hv⟩ := delete e h hz
  obtain ⟨u,last,out⟩ := finish e hv
  exact ⟨u,⟨v,by rw [if_neg h]; exact ⟨x,y,z,r1,r2,r3,r4⟩,last⟩,out⟩

end Libp2p.McDropTail.X86_64
