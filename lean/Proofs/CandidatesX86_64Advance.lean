import Proofs.CandidatesX86_64Compare
namespace Libp2p.Candidates.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request} {m n : Mem}

variable {xs : List Index} {i j : Nat}

private theorem advancePeer (p : Word) (k : Nat) : peer p k + 184#64 = peer p (k+1) := peer_next p k

private def beforePath : List (Fin 86) := [78,79,80,81]

private theorem redirect (t : Cpu) (pc : t.rip = b+378) (ok : canonical (b+12#64) = true) :
    restart t = t.setRip (b+12) := by
  simp [restart,Cpu.setRipChecked,Cpu.setRip,pc,BitVec.add_assoc,ok]

private theorem before (e : Boundary r b s q)
    (h : Frame b s t q m 360 i j) (z : Data s q xs m)
    : ∃ u, Segment r b t (phase b s q i j beforePath) u ∧ u.rip = b+378 ∧ u.ms = none ∧ ImageLoaded b u.mem ∧ Frame b s (u.setRip (b+12)) q m 12 (i+1) j := by
  apply runPhase e (xs:=beforePath)
  obtain ⟨pc,live,stack,ptrEq,argEq,pEq,cEq,idx,outCount,mem,kept⟩ := h
  obtain ⟨rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx⟩ := kept
  have imageNow : ImageLoaded b m := loaded e z.full
  have ok12 : canonical (b+12#64) = true := e.targets 12 (by decide)
  have valueStride := (z.transfer e).2.1
  have allowstride := e.sourceR _ _ (.stride)
  simp [peers,column,arg,ptr,read,BitVec.add_assoc] at valueStride allowstride
  simp [ptr,arg,peers,column,read,BitVec.add_assoc] at pc live stack ptrEq argEq pEq cEq idx outCount mem
  simp [Frame,Kept,Preserved,trace,Located,roll,phase,mark,ptr,arg,peers,column,
      effect,load,store,permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,
      Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,restart,
      OnStreamClose.X86_64.eqFlag,below,ShellSize.X86_64.trunc_quad,aboveEq,
      Slot.X86_64.trunc_double,Slot.low32,
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),
      beforePath,inc,advancePeer,entry_next,valueStride,allowstride,ok12,pc,live,stack,ptrEq,argEq,pEq,cEq,idx,outCount,mem,rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx,imageNow]

theorem nextRun (e : Boundary r b s q)
    (h : Frame b s t q m 360 i j) (z : Data s q xs m)
    : ∃ u, Segment r b t (phase b s q i j nextPath) u ∧ Frame b s u q m 12 (i+1) j := by
  obtain ⟨v,run,pc,live,image,post⟩ := before e h z
  have ok : canonical (b+12#64) = true := e.targets 12 (by decide)
  have one : Located b v [82] := by simp [Located,offsets,pc,live,image]
  have obs : trace v [82] = phase b s q i j [82] := by
    simp [trace,observationAt,phase,mark,pc,offsets,word]
  have last := one.run e.code (by simp [obs,phase,mark,permits])
  rw [obs] at last
  have just : roll v [82] = restart v := by rw [roll,roll,effect,if_pos (by decide)]
  rw [just,redirect v pc ok] at last
  exact ⟨_,run.append last,post⟩

end Libp2p.Candidates.X86_64
