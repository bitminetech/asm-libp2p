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

private def beforePath : List (Fin 62) := [50, 51, 52, 53, 54, 55]

private theorem redirect (t : Cpu) (pc : t.rip = b+256) (ok : canonical (b+121#64) = true) :
    back t = t.setRip (b+121) := by
  simp [back,Cpu.setRipChecked,Cpu.setRip,pc,BitVec.add_assoc,ok]

private theorem shiftBefore (e : Boundary r b s q)
    (h : AtCmp b s t q m i j x (key 0 (q.score y))) (z : Data s q xs m)
    (fit : j+1 < q.input.length) (found : xs[j]? = some y)
    (cmp : (key 0 (q.score y) < key (-1) (q.score x)))
    : ∃ u, Segment r b t (phase b s j y beforePath) u ∧ u.rip = b+256 ∧ u.ms = none ∧ ImageLoaded b u.mem ∧ AtPhase b s (u.setRip (b+121)) q (m.writeSize .d (cell (ptr s) (j+1)) (y.setWidth 64)) (.inner i j x) := by
  apply runPhase e (xs:=beforePath)
  obtain ⟨⟨pc,live,stack,ptrEq,tblEq,count,idx,mem,kept⟩,⟨inner,saved,held⟩,raw⟩ := h
  obtain ⟨rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx⟩ := kept
  have imageNow : ImageLoaded b m := loaded e z.safe
  have ok261 : canonical (b+261#64) = true := e.targets 261 (by decide)
  have ok121 : canonical (b+121#64) = true := e.targets 121 (by decide)
  have rd := z.contents _ _ found
  have grant := e.listR j (by omega)
  simp [ptr,table,read] at rd grant
  have after := loaded e (Data.set e z fit y).safe
  have wr : r.write (cell (ptr s) (j+1)) 4 := e.listW _ fit
  simp [ptr] at after wr
  simp [ptr,arg,table,read,BitVec.add_assoc] at pc live stack ptrEq tblEq count idx mem  inner saved held raw
  simp [BitVec.lt_def] at cmp
  have test := Nat.not_le.mpr cmp
  simp [Frame,AtPhase,AtNew,AtOld,AtCmp,Carry,Kept,Preserved,trace,Located,roll,phase,mark,ptr,arg,table,
      effect,load,store,permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,
      Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,previous,
      OnStreamClose.X86_64.eqFlag,below,ShellSize.X86_64.trunc_quad,aboveEq,
      ShellSize.X86_64.multiplied,
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),
      beforePath,scaled,inc,narrow,scoreAt,rd,grant,cmp,test,prevCell,priorIndex,after,wr,ok261,ok121,pc,live,stack,ptrEq,tblEq,count,idx,mem,inner,saved,held,raw,rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx,imageNow]

theorem shiftRun (e : Boundary r b s q)
    (h : AtCmp b s t q m i j x (key 0 (q.score y))) (z : Data s q xs m)
    (fit : j+1 < q.input.length) (found : xs[j]? = some y)
    (cmp : (key 0 (q.score y) < key (-1) (q.score x)))
    : ∃ u, Segment r b t (phase b s j y shiftPath) u ∧ AtPhase b s u q (m.writeSize .d (cell (ptr s) (j+1)) (y.setWidth 64)) (.inner i j x) := by
  obtain ⟨v,run,pc,live,image,post⟩ := shiftBefore (y:=y) e h z fit found cmp
  have ok : canonical (b+121#64) = true := e.targets 121 (by decide)
  have one : Located b v [56] := by simp [Located,offsets,pc,live,image]
  have obs : trace v [56] = phase b s j y [56] := by
    simp [trace,observationAt,phase,mark,pc,offsets,word]
  have last := one.run e.code (by simp [obs,phase,mark,permits])
  rw [obs] at last
  have just : roll v [56] = back v := by rw [roll,roll,effect,if_pos (by decide)]
  rw [just,redirect v pc ok] at last
  exact ⟨_,run.append last,post⟩

end Libp2p.SortScore.X86_64
