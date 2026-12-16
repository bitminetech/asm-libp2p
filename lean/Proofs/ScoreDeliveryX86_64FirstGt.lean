import Proofs.ScoreDeliveryX86_64Memory
namespace Libp2p.ScoreDelivery.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}

open BehaviourPenalty.X86_64 (Masked stickyBits)
open X86.SoftFloat

theorem firstGt (e : Boundary r b s q) (_act : active q) (h : AtSite s t q (b+108) s.mem s.mxcsr)
    (c : fcmp binary64 (increase .x86_64 q.firstCount).1 q.firstCap = .gt) :
    ∃ u, Segment r b t (firstBlock b s q) u ∧
      AtSite s u q (b+154) (write s.mem (cell s.regs.rdi q+24) (capped .x86_64 q.firstCount q.firstCap))
        (accrue .x86_64 raiseBits s.mxcsr q.firstCount q.firstCap) := by
  obtain ⟨pc,live,mem,csr,ptr,topic,stack,two,held⟩ := h
  have image : ImageLoaded b s.mem := e.codeImage
  have good : Good s.mxcsr := ⟨e.masked,e.rounding⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,cnt,cap,_⟩ := e.fields
  have rd := e.firstCounter
  have limit := e.firstLimit
  have wr := e.firstWrite
  have j0 := e.c139
  have j1 := e.c145
  have j2 := e.c149
  have a1 := addOneEq q.firstCount
  have m1 := good.raise (increase .x86_64 q.firstCount).2
  have m2 := m1.raise (minimumFlags .x86_64 (increase .x86_64 q.firstCount).1 q.firstCap)
  have cc := cmpFlags (increase .x86_64 q.firstCount).1 q.firstCap
  simp [read,saved,Good,raiseBits,BitVec.or_assoc] at cnt cap rd limit wr j0 j1 j2 pc two held a1 good m1 m2
  have ordered : fcmp binary64 (increase .x86_64 q.firstCount).1 q.firstCap ≠ .unord := by rw [c]; decide
  have answer := strict _ _ ordered (by rw [c]; decide)
  have other := (minFlags _ _ ordered).trans cc
  let path : List (Fin 55) := [26, 27, 28, 29, 30, 31, 36, 37]
  have all : Located b t path ∧ trace t path = firstBlock b s q ∧
      (∀ o ∈ firstBlock b s q, permits r o) ∧
      AtSite s (roll t path) q (b+154) (write s.mem (cell s.regs.rdi q+24) (capped .x86_64 q.firstCount q.firstCap))
      (accrue .x86_64 raiseBits s.mxcsr q.firstCount q.firstCap) := by
    simp [path,AtSite,trace,Located,roll,effect,load,plus,test,permits,observationAt,
    instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.zero,
    Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
    Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,
    OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.eqFlag,ShellSize.X86_64.trunc_quad,
    (show Value.trunc .d 0#64 = 0#64 by decide),Cpu.setXmm,Cpu.getXmm,
    BehaviourPenalty.X86_64.Masked,pc,live,mem,ptr,topic,stack,csr,saved,held,firstBlock,image,cnt,cap,rd,limit,wr,j0,j1,j2,good,m1,m2,two,BehaviourPenalty.X86_64.add,
    varithLow,varithCall,compareLow,takeMin,vminmaxLow,vminmaxFlags,Size.bits,
    show (Size.q == Size.q) = true by decide, Cc.eval,Flags.fcmpFlags,
    a1,cc,c,answer,accrue,raiseBits,capped,BitVec.or_assoc,other]
  exact ⟨_,all.2.1 ▸ all.1.run e.code (all.2.1.symm ▸ all.2.2.1),all.2.2.2⟩

end Libp2p.ScoreDelivery.X86_64
