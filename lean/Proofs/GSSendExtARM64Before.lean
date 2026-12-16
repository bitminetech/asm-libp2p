import Proofs.GSSendExtARM64Init
namespace Libp2p.GSSendExt.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open SeenFind (AtByte)

theorem reserveRun (e : CallBoundary b s q) (h : Start s t (b+24)) :
    ∃ u, Segment b t (reservePhase b s) u ∧ Args s u (b+7600) (b+44) (submitted b s) := by
  obtain ⟨⟨ip,live,stk,env,regs,fp,mem⟩,pt,ar⟩ := h
  have im := loaded e (widen (spilled s) (fun _ z => .inl z))
  have im1 := loaded e (widen (firstStore s) (inside s q))
  have im2 := loaded e (widen (preparedOk s) (inside s q))
  have w1 := (e.request 16 (by decide) (by decide)).2
  have w2 := (e.request 24 (by decide) (by decide)).2
  have g1 := ((spilled s).2.2.1 _ _).trans w1
  have g2 := ((firstStore s).2.2.1 _ _).trans w2
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,saved,prepare,four,Kept] at ip live stk env fp mem pt ar im im1 im2 g1 g2
  have same := env
  simp [ambient,stk,live] at same
  let path : List (Fin 30) := [6, 7, 8, 9, 10]
  have all : Located b t path ∧ trace b t path = reservePhase b s ∧
      (roll b t path).pc = b+7600 ∧ (roll b t path).status = .Running ∧ (roll b t path).sp = frame s ∧ ambient (roll b t path) = ambient {s with sp := frame s} ∧ Kept s (roll b t path) ∧ (roll b t path).readReg64 .x29 = frame s ∧ (roll b t path).mem = submitted b s ∧ ptr (roll b t path) = ptr s ∧ arg (roll b t path) = arg s ∧ (roll b t path).readReg64 .lr = b+44 := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,GSAlloc.ARM64.carryFlag,
      word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,
      ip,live,stk,env,fp,mem,Kept,ambient,same,pt,ar,im,im1,im2,g1,g2,reservePhase,saved,prepare,four,submitted]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 2#5 (by decide)]
      simpa [State.readReg64,RegFile.read,h31] using regs i hi h29 h30 h31
  obtain ⟨l,tr,pc,lv,st,am,rg,ft,me,pt,ar,lr⟩ := all
  exact ⟨_,tr ▸ l.run,pc,lv,st,am,rg,ft,me,pt,ar,lr⟩

end Libp2p.GSSendExt.ARM64
