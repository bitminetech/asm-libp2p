import Proofs.ScoreMeshLeaveX86_64Memory
namespace Libp2p.ScoreMeshLeave.X86_64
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

theorem penalty (e : Boundary r b s q)
    (h0 : enabled q) (h1 : occupied q) (h2 : configured q) (h3 : joined q) (h4 : mature q) (h5 : Binary64.less .x86_64 q.deliveries q.threshold = true) :
    ∃ t, Segment r b s (events b s q) t ∧ Complete s t q := by
  let path : List (Fin 27) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26]
  have he : eligible q := by
    exact ⟨⟨h1,h2,h0⟩,h3,h4⟩
  have hc : charge .x86_64 q := ⟨he,h5⟩
  have cf : Binary64.less .x86_64 q.deliveries q.threshold = true := h5
  have g0 : q.scoring ≠ 0#64 := by simpa [enabled] using h0
  have g1 : q.used ≠ 0#64 := by simpa [occupied] using h1
  have g2 : q.flags &&& 2#64 ≠ 0#64 := by simpa [configured] using h2
  have g3 : q.member &&& 2#64 ≠ 0#64 := by simpa [joined] using h3
  have g4 : ¬q.now - q.graft ≤ q.activation := by unfold mature at h4; bv_omega
  have codeAfter := fun v => (afterStore e hc v).1
  have retAfter := fun v => (afterStore e hc v).2
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9⟩ := e.fields
  have a0 := e.scoring
  have a1 := e.used
  have a2 := e.flags
  have a3 := e.member
  have a4 := e.now
  have a5 := e.graft
  have a6 := e.activation
  have a7 := e.deliveries
  have a8 := e.threshold
  have a9 := e.failure
  have wr := e.writeFailure
  have can := e.canonicalRet
  have exit := e.exitPC
  simp [ret,read] at v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 can exit a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 wr
  simp [ret] at codeAfter retAfter
  have cc := controlCmp s.mxcsr q.threshold q.deliveries
  have cs := controlSum (s.mxcsr ||| SoftFloat.preFlags SoftFloat.binary64 false q.threshold q.deliveries) true q.threshold q.deliveries
  let d := SoftFloat.faddsub SoftFloat.binary64 0 true q.threshold q.deliveries
  let m := s.mxcsr ||| SoftFloat.preFlags SoftFloat.binary64 false q.threshold q.deliveries
  let sq := SoftFloat.fmul SoftFloat.binary64 0 d.1 d.1
  have cm := controlMul (m ||| d.2) d.1 d.1
  have ca := controlSum ((m ||| d.2) ||| sq.2) false sq.1 q.failure
  dsimp only [m,sq,d] at cm ca
  have all : Located b s path ∧ trace s path = events b s q ∧
      (∀ o ∈ events b s q, permits r o) ∧ Complete s (roll s path) q := by
    simp [events,route,path,Complete,ABI,trace,Located,roll,effect,load,test,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      OnStreamClose.X86_64.zero,Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,e.readReturn,
      OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.eqFlag,MplexEmit.X86_64.belowEq,
      ShellSize.X86_64.trunc_quad,(show Value.trunc .d 0#64 = 0#64 by decide),
      Cpu.setXmm,Cpu.getXmm,Xmms.set,Xmms.get,saved,compareLow,arith,
      BehaviourPenalty.X86_64.Masked,cmpBelow,exit,can,e.masked,e.rounding,
      varithLow,varithCall,Size.bits,show (Size.q == Size.q) = true by decide,
      cc.1,cc.2,cs.1,cs.2,cm.1,cm.2,ca.1,ca.2,
      result,applyUpdate,reference,finalFlags,updated,Binary64.penalty,
      he,hc,h0,h1,h2,h3,h4,h5,g0,g1,g2,g3,g4,cf,codeAfter,retAfter,v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,wr]
  exact ⟨_,all.2.1 ▸ all.1.run e.code (all.2.1.symm ▸ all.2.2.1),all.2.2.2⟩

end Libp2p.ScoreMeshLeave.X86_64
