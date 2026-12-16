import Requirements.StreamProposeARM64Equal
import Proofs.StreamProposeARM64Start
namespace Libp2p.StreamPropose.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}
open StreamQueue (Bytes Clear)
open StreamQueue.ARM64 (self weaken keep wordStable byteStable)

theorem appFirst (e : CallBoundary b s q) (side : q.proposals ≠ 0) :
    ∃ t, Segment b s (appTrace b s q) t ∧ Fixed s t ∧ t.readReg64 .x29 = frame s ∧ AppArgs b s t q := by
  let xs : List (Fin 26) := [0, 1, 2, 3, 4, 5, 6, 18, 19, 20, 21, 22, 23]
  have st := savedStable s
  have pa := pairStable s q
  have im := loaded e (widenLocal st)
  have im1 := loaded e (widenLocal pa)
  have im2 := loaded e (widenLocal (appStable s q))
  have al := spAlignedOf s e.stackAlignment
  have al2 := spAlignedOf ({s with sp := frame s} : State) (frameAligned e)
  have w0 := (e.stack 0 (by decide)).2
  have w1 := (e.stack 1 (by decide)).2
  have w2 := (st.2.2.1 _ _).trans (e.stack 2 (by decide)).2
  have w3 := (st.2.2.1 _ _).trans (e.stack 3 (by decide)).2
  have w4 := (pa.2.2.1 _ _).trans (e.stack 4 (by decide)).2
  have rd := st.2.1 _ _ e.requestR
  have rd1 := pa.2.1 _ _ e.listR
  have rd2 := pa.2.1 _ _ e.indexR
  have val := (keep st (a:=arg s) (fun j hj => e.requestApart j (by omega))).trans e.data.1
  have val1 := listValue e
  have val2 := indexValue e _ pa
  have ready := indexWord q
  have nz : word q.proposals ≠ 0 := nonzero e.valid side
  simp [arg,HeapFree.ARM64.arg,src,appState,application,pair,ptr,HeapFree.ARM64.ptr,saved,spill,frame,State.spAligned,State.readReg64,Reg.x29,Reg.lr,
    RegFile.read,word,BitVec.sub_eq_add_neg,BitVec.add_assoc] at im im1 im2 al al2 w0 w1 w2 w3 w4 rd rd1 rd2 val val1 nz val2 ready
  have check : Located b s xs ∧ trace b s xs = appTrace b s q ∧ Fixed s (roll b s xs) ∧
      (roll b s xs).readReg64 .x29 = frame s ∧ AppArgs b s (roll b s xs) q := by
    simp (config := {decide := true}) [xs,trace,Located,roll,scalar,r64,address,accesses,instructions,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.spAligned,RegFile.read,RegFile.write,Reg.lr,Reg.x29,ambient,allowed,Fixed,Kept,
      ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,word,
      BitVec.sub_eq_add_neg,BitVec.add_assoc,AppArgs,appTrace,appState,application,pair,src,frame,saved,spill,
      e.code,e.start,e.running,im,im1,im2,al,al2,w0,w1,w2,w3,w4,rd,rd1,rd2,val,val1,nz,val2,ready]
    intro i hi h29 h30
    simp [show i ≠ 0#5 from smallReg hi (by decide),show i ≠ 1#5 from smallReg hi (by decide),
      show i ≠ 2#5 from smallReg hi (by decide),show i ≠ 3#5 from smallReg hi (by decide),show i ≠ 4#5 from smallReg hi (by decide),show i ≠ 5#5 from smallReg hi (by decide),show i ≠ 6#5 from smallReg hi (by decide),show i ≠ 7#5 from smallReg hi (by decide),h29,h30]
  obtain ⟨loc,tr,out⟩ := check
  exact ⟨_,tr ▸ loc.run,out⟩

end Libp2p.StreamPropose.ARM64
