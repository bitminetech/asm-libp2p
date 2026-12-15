import Proofs.PeerEvictX86_64Call

namespace Libp2p.PeerEvict.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights Preserved)
open VarintPut.X86_64 (Observation Region Within)
open ShellAddress.X86_64 (widened)
set_option maxRecDepth 18000
set_option maxHeartbeats 11000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t : Cpu} {q : Request} {i : Nat}


theorem finish (e : Boundary r b s q) (h : Resume b s t q) :
    ∃ f, Segment r b t (afterCall b s) f ∧ Frame s f ∧ f.regs.rax = 0#64 ∧
      f.mem = expected b s q ∧ f.mem.readSize .q s.regs.rcx = result q ∧ Footprint s f q := by
  have im : ImageLoaded b t.mem := by
    unfold ImageLoaded
    rw [← e.codeImage]
    apply List.map_congr_left
    intro j hj
    exact congrArg UInt8.ofBitVec (h.footprint _ fun ha => (apart e ha).1 ⟨j,List.mem_range.mp hj,rfl⟩)
  have st : Stable (changed s q) s.mem t.mem := h.footprint
  have ret := st.read (p := s.regs.rsp) (fun _ j z => (apart e z).2.2.2 j)
  have prev := h.held
  have can := e.canonicalRet
  simp only [Preserved] at prev
  simp only [link] at can
  let path : List (Fin 29) := [26,27,28]
  have proof : Located b t path ∧ trace t path = afterCall b s ∧ Frame s (roll t path) ∧
      (roll t path).regs.rax = 0#64 ∧ (roll t path).mem = t.mem := by
    simp [path,afterCall,Frame,Preserved,roll,trace,Located,offsets,effect,effectWith,store,load,observationAt,instructions,sites,
      Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,Value.writeView,Cpu.undefBit,
      ShellSize.X86_64.multiplied,widened,show Value.trunc .d 0#64 = 0#64 from by decide,
      BitVec.add_assoc,zero,BitVec.sub_add_cancel,h.stack,h.pc,h.live,im,ret,link,can]
    exact prev
  have run := proof.1.run e.code (by rw [proof.2.1]; simp [afterCall,permits,e.readReturn])
  obtain ⟨abi,status,mem⟩ := proof.2.2
  refine ⟨_,proof.2.1 ▸ run,abi,status,mem.trans h.memory,?_,?_⟩
  · rw [mem,h.output]
  · unfold Footprint; rw [mem]; exact h.footprint

end Libp2p.PeerEvict.X86_64
