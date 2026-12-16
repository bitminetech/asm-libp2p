import Proofs.GSSendGraftARM64CopyRun
namespace Libp2p.GSSendGraft.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open SeenFind (AtByte)

open GSRpc (code emit encoding emit_append)

theorem queueRun (e : CallBoundary b s q) (res : Reserved b s q) (nz : place q ≠ 0) {p src : Word}
    (h : Copying s t (b+260) src p 0 (bytes b s q)) :
    ∃ u, Segment b t (queuePhase b s) u ∧ Args s u (b-1408) (b+276) (offered b s q) := by
  obtain ⟨⟨ip,live,stk,env,regs,fp,ar,off,mem⟩,pt,src0,len⟩ := h
  have st := thenWrite res.full (widen (bytesStable e.valid nz b s) (fun _ h => .inl (.inr (.inl h))))
  have im := fullImage e st
  have peer := peerAfter e res nz
  have rd := (e.request 40 (by decide) (by decide)).1
  have wr := (e.request 8 (by decide) (by decide)).2
  have imFilled := fullImage e (thenWrite res.full (widen (fillStable e.valid nz b s) (workInside s q)))
  rw [fillEq] at imFilled
  have g1 := st.2.1 _ _ rd
  have g2 := (st.2.2.1 _ _).trans wr
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,atPayload,GSSendGraft.address,offered,fillEq,Kept] at ip live stk env fp mem ar pt peer g1 g2 im imFilled
  have same := env
  simp [ambient,stk,live] at same
  let path : List (Fin 72) := [65, 66, 67, 68]
  have all : Located b t path ∧ trace b t path = queuePhase b s ∧
      (roll b t path).pc = b-1408 ∧ (roll b t path).status = .Running ∧ (roll b t path).sp = frame s ∧ ambient (roll b t path) = ambient {s with sp := frame s} ∧ Kept s (roll b t path) ∧ (roll b t path).readReg64 .x29 = frame s ∧ (roll b t path).mem = offered b s q ∧ ptr (roll b t path) = ptr s ∧ arg (roll b t path) = arg s ∧ (roll b t path).readReg64 .lr = b+276 := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,GSAlloc.ARM64.carryFlag,
      word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,
      ip,live,stk,env,fp,mem,Kept,ambient,same,ar,pt,peer,g1,g2,im,imFilled,queuePhase,offered,fillEq]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 0#5 (by decide),keepSmall hi 2#5 (by decide),keepSmall hi 3#5 (by decide)]
      simpa [State.readReg64,RegFile.read,h31] using regs i hi h29 h30 h31
  obtain ⟨l,tr,pc,lv,st,am,rg,ft,me,pt,ar,lr⟩ := all
  exact ⟨_,tr ▸ l.run,pc,lv,st,am,rg,ft,me,pt,ar,lr⟩

end Libp2p.GSSendGraft.ARM64
