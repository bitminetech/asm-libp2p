import Proofs.GSSendPartialARM64Measure
import Proofs.GSSendPartialARM64Lengths
namespace Libp2p.GSSendPartial.ARM64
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

theorem reserveRun (e : CallBoundary b s q) {desc : Word} (h : Counting desc s t (b+64) 0 (rpc q).length (buffered s q)) :
    ∃ u, Segment b t (reservePhase b s) u ∧ Args s u (b+7472) (b+84) (submitted b s q) := by
  obtain ⟨ip,live,stk,env,regs,fp,pt,ar,z,d,mem⟩ := h
  have savedArg : peek (buffered s q) (frame s+24) = arg s := by
    unfold buffered spills
    refine (freshWord (x:=frame s+24) (y:=frame s+32) (eventPtr s) ?_).trans (readWordWrite _ _ _)
    exact fun _ h => apart (p:=frame s) (i:=24) (j:=32) (by decide) (by decide) (by decide) h
  have rd := (spilled s).2.1 _ _ (e.stack 24 (by decide)).1
  have alg := spAlignedOf ({s with sp := frame s} : State) (alignment e).1
  have im := loaded e (widen (bufferOk s q) (inside s q))
  have im1 := loaded e (widen (firstStore s q) (inside s q))
  have im2 := loaded e (widen (preparedOk s q) (inside s q))
  have w1 := (e.request 16 (by decide) (by decide)).2
  have w2 := (e.request 24 (by decide) (by decide)).2
  have g1 := ((bufferOk s q).2.2.1 _ _).trans w1
  have g2 := ((firstStore s q).2.2.1 _ _).trans w2
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,saved,prepare,rpc,sized,buffered,Kept] at savedArg rd alg d ip live stk env fp mem pt ar im im1 im2 g1 g2
  have same := env
  simp [ambient,stk,live] at same
  let path : List (Fin 61) := [16, 17, 18, 19, 20]
  have all : Located b t path ∧ trace b t path = reservePhase b s ∧
      (roll b t path).pc = b+7472 ∧ (roll b t path).status = .Running ∧ (roll b t path).sp = frame s ∧ ambient (roll b t path) = ambient {s with sp := frame s} ∧ Kept s (roll b t path) ∧ (roll b t path).readReg64 .x29 = frame s ∧ (roll b t path).mem = submitted b s q ∧ ptr (roll b t path) = ptr s ∧ arg (roll b t path) = arg s ∧ (roll b t path).readReg64 .lr = b+84 := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,GSAlloc.ARM64.carryFlag,
      word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,
      ip,live,stk,env,fp,mem,Kept,ambient,same,pt,ar,d,im,im1,im2,g1,g2,savedArg,rd,alg,reservePhase,saved,prepare,rpc,sized,buffered,submitted]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 1#5 (by decide),keepSmall hi 2#5 (by decide)]
      simpa [State.readReg64,RegFile.read,h31] using regs i hi h29 h30 h31
  obtain ⟨l,tr,pc,lv,st,am,rg,ft,me,pt,ar,lr⟩ := all
  exact ⟨_,tr ▸ l.run,pc,lv,st,am,rg,ft,me,pt,ar,lr⟩

theorem beforeRun (e : CallBoundary b s q) : ∃ t, Segment b s (before b s q) t ∧ Args s t (b+7472) (b+84) (submitted b s q) := by
  obtain ⟨_,p,h⟩ := beginHeader e
  obtain ⟨_,_,p1,h1⟩ := measureRun e q.parts h (startRoom e.valid _) e.fields.desc
  simp only [show (0 : Word) = 0#64 from rfl,BitVec.zero_add] at h1
  obtain ⟨u,p2,h2⟩ := reserveRun e h1
  exact ⟨u,(p.append p1).append p2,h2⟩

end Libp2p.GSSendPartial.ARM64
