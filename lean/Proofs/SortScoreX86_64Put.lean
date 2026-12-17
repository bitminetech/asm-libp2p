import Proofs.SortScoreX86_64Scaled
namespace Libp2p.SortScore.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request} {m n : Mem}

variable {xs : List Peer} {i j : Nat} {x y : Peer}

private def beforePath : List (Fin 62) := [57, 58]

private theorem redirect (t : Cpu) (pc : t.rip = b+269) (ok : canonical (b+8#64) = true) :
    restart t = t.setRip (b+8) := by
  simp [restart,Cpu.setRipChecked,Cpu.setRip,pc,BitVec.add_assoc,ok]

private theorem putBefore (e : Boundary r b s q)
    (h : AtPhase b s t q m (.place i j x)) (z : Data s q xs m)
    (fit : j < q.input.length)
    : ∃ u, Segment r b t (phase b s j 0 beforePath) u ∧ u.rip = b+269 ∧ u.ms = none ∧ ImageLoaded b u.mem ∧ AtPhase b s (u.setRip (b+8)) q (m.writeSize .d (cell (ptr s) j) (x.setWidth 64)) (.outer (i+1)) := by
  apply runPhase e (xs:=beforePath)
  obtain ⟨⟨pc,live,stack,ptrEq,tblEq,count,idx,mem,kept⟩,⟨inner,saved,held⟩⟩ := h
  obtain ⟨rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx⟩ := kept
  have imageNow : ImageLoaded b m := loaded e z.safe
  have ok8 : canonical (b+8#64) = true := e.targets 8 (by decide)
  have after := loaded e (Data.set e z fit x).safe
  have wr : r.write (cell (ptr s) j) 4 := e.listW _ fit
  simp [ptr] at after wr
  simp [ptr,arg,table,read,BitVec.add_assoc] at pc live stack ptrEq tblEq count idx mem  inner saved held
  simp [Frame,AtPhase,AtNew,AtOld,AtCmp,Carry,Kept,Preserved,trace,Located,roll,phase,mark,ptr,arg,table,
      effect,load,store,permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,
      Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,previous,
      OnStreamClose.X86_64.eqFlag,below,ShellSize.X86_64.trunc_quad,aboveEq,
      ShellSize.X86_64.multiplied,
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),
      beforePath,scaled,inc,narrow,scoreAt,after,wr,ok8,pc,live,stack,ptrEq,tblEq,count,idx,mem,inner,saved,held,rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx,imageNow]

theorem putRun (e : Boundary r b s q)
    (h : AtPhase b s t q m (.place i j x)) (z : Data s q xs m)
    (fit : j < q.input.length)
    : ∃ u, Segment r b t (phase b s j 0 putPath) u ∧ AtPhase b s u q (m.writeSize .d (cell (ptr s) j) (x.setWidth 64)) (.outer (i+1)) := by
  obtain ⟨v,run,pc,live,image,post⟩ := putBefore e h z fit
  have ok : canonical (b+8#64) = true := e.targets 8 (by decide)
  have one : Located b v [59] := by simp [Located,offsets,pc,live,image]
  have obs : trace v [59] = phase b s j 0 [59] := by
    simp [trace,observationAt,phase,mark,pc,offsets,word]
  have last := one.run e.code (by simp [obs,phase,mark,permits])
  rw [obs] at last
  have just : roll v [59] = restart v := by rw [roll,roll,effect,if_neg (by decide),if_pos (by decide)]
  rw [just,redirect v pc ok] at last
  exact ⟨_,run.append last,post⟩

end Libp2p.SortScore.X86_64
