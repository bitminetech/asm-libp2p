import Proofs.ConnProposeMuxerX86_64Memory
namespace Libp2p.ConnProposeMuxer.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


theorem prefix10 (e : Boundary r b s q) (hf : fits q) (hy : yamux q) (hm : ¬mplex q) :
    ∃ u, Segment r b s (start b s q) u ∧ Cursor b s u q 0 ∧ u.mem = booked s q := by
  let path : List (Fin 28) := [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17]
  obtain ⟨us,fl,mux,_⟩ := e.fields
  have cap := capacity e.valid
  have gu := e.used
  have gf := e.flags
  have gm := e.muxers
  have gw := e.flagsW
  have gw2 := e.usedW
  have st := flagged (initial s q)
  have im := loaded e st
  have im2 := loaded e (bookedStable s q)
  have yv : ¬q.muxers &&& 1#64 = 0#64 := hy
  have mv : updated q &&& 128#64 = 0#64 := Classical.byContradiction hm
  have order : s.regs.rdi + (word q.used + 160#64) = dest s.regs.rdi q := by unfold dest; rw [BitVec.add_assoc, BitVec.add_comm (word q.used)]; rfl
  have gc41 := e.c41
  have gc53 := e.c53
  have gc103 := e.c103
  have testEq (f : Flags) (af : Bool) : Cc.eval .ne (Flags.logic .d (q.muxers &&& 1#64) af f) = true := by
    simpa [yv] using logicTest f af q.muxers
  simp [read,write,ret,BitVec.add_assoc,word,BitVec.ofNat_add,dest,updated,sent,booked,book,hy] at us fl mux gu cap gf gm gw gw2 im im2 yv mv gc41 gc53 gc103 order
  have all : Located b s path ∧ trace s path = start b s q ∧
      (∀ o ∈ start b s q, permits r o) ∧
      Cursor b s (roll s path) q 0 ∧ (roll s path).mem = booked s q := by
    simp [start,path,Cursor,word,Preserved,Kept,trace,Located,roll,effect,effectWith,load,store,mark,test,maskTest,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      OnStreamClose.X86_64.zero,Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,e.readReturn,
      e.c41,e.c53,e.c83,e.c103,e.c109,logicTest,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.eqFlag,
      ShellSize.X86_64.trunc_quad,(show Value.trunc .d 0#64 = 0#64 by decide),
      (show Value.trunc .d 1#64 = 1#64 by decide),(show Value.trunc .d 34#64 = 34#64 by decide),
      hf,testEq,us,fl,mux,gu,cap,gf,gm,gw,gw2,im,im2,yv,mv,gc41,gc53,gc103,order,hm,hy,source,dest,booked,book,sent,updated,BitVec.ofNat_add]
  exact ⟨_,all.2.1 ▸ all.1.run e.code (all.2.1.symm ▸ all.2.2.1),all.2.2.2⟩

end Libp2p.ConnProposeMuxer.X86_64
