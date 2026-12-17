import Proofs.ShellDropARM64WindowsCheck
namespace Libp2p.ShellDrop.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory} {l : Lease} {q : Request}
open ShellConnEvent


def AtClose (b : Word) (s : State) (l : Lease) (q : Request) (u : State) : Prop :=
  u.pc = api b ∧ u.status = .Running ∧ Retained s u ∧ u.sp = frame s ∧
  u.mem = result s q ∧ u.readReg64 .x0 = l.socket ∧ u.readReg64 .lr = resume b

theorem take (e : Boundary b s l q) (ok : Fits q) (h : Checked b s q v) :
    ∃ u, Single b v (takeTrace b s q) u ∧ AtClose b s l q u := by
  obtain ⟨ip,alive,held,stk,mem,ctx,ev,err,off,count,size⟩ := h
  rw [if_pos ok] at ip
  obtain ⟨r3,v3⟩ := borrowed e .handle
  obtain ⟨r4,v4⟩ := borrowed e .error
  obtain ⟨r5,v5⟩ := borrowed e .socket
  obtain ⟨heldReg,heldVec,heldTP⟩ := held
  have h0 := initialOK s q
  have im0 := loaded e h0
  have w0 := (h0.2.2.1 _ _).trans (e.write ok _ .w0)
  have h1 := preserve (p:=(events s+16)) (v:=(word q.count+32)) ok h0 .w0
  have im1 := loaded e h1
  have w1 := (h1.2.2.1 _ _).trans (e.write ok _ .w1)
  have h2 := preserve (p:=(dest (events s) q)) (v:=32) ok h1 .w1
  have im2 := loaded e h2
  have w2 := (h2.2.2.1 _ _).trans (e.write ok _ .w2)
  have h3 := preserve (p:=(dest (events s) q+8)) (v:=6) ok h2 .w2
  have im3 := loaded e h3
  have w3 := (h3.2.2.1 _ _).trans (e.write ok _ .w3)
  have h4 := preserve (p:=(dest (events s) q+16)) (v:=q.handle) ok h3 .w3
  have im4 := loaded e h4
  have w4 := (h4.2.2.1 _ _).trans (e.write ok _ .w4)
  have h5 := preserve (p:=(dest (events s) q+24)) (v:=q.value) ok h4 .w4
  have im5 := loaded e h5
  have w5 := (h5.2.2.1 _ _).trans (e.write ok _ .w5)
  have h6 := preserve (p:=(entry s)) (v:=(-1)) ok h5 .w5
  have im6 := loaded e h6
  have w6 := (h6.2.2.1 _ _).trans (e.write ok _ .w6)
  have h7 := preserve (p:=(entry s+16)) (v:=0) ok h6 .w6
  have im7 := loaded e h7
  have w7 := (h7.2.2.1 _ _).trans (e.write ok _ .w7)
  have h8 := preserve (p:=(entry s+24)) (v:=0) ok h7 .w7
  have im8 := loaded e h8
  simp [entry,events,errorPtr,frame,api,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,saved,dest,result,commit,appendRecord,record,count_eq ok,ok,e.closed,Request.length] at r3 v3 r4 v4 r5 v5 ip stk mem ctx ev err off count size w0 im1 w1 im2 w2 im3 w3 im4 w4 im5 w5 im6 w6 im7 w7 im8 im0
  apply execute (xs:=takePath)
  simp [AtClose,takePath,takeTrace,Retained,State.readVReg128,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,entry,events,errorPtr,frame,api,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,saved,
    dest,result,commit,appendRecord,record,count_eq ok,ok,e.closed,Request.length,
    alive,heldVec,heldTP,r3,v3,r4,v4,r5,v5,ip,stk,mem,ctx,ev,err,off,count,size,w0,im1,w1,im2,w2,im3,w3,im4,w4,im5,w5,im6,w6,im7,w7,im8,im0]
  refine ⟨?_,heldVec⟩
  intro j lo hi
  have g0 : j ≠ 0#5 := by intro hz;subst j;revert lo hi;decide
  have g2 : j ≠ 2#5 := by intro hz;subst j;revert lo hi;decide
  have g4 : j ≠ 4#5 := by intro hz;subst j;revert lo hi;decide
  have g5 : j ≠ 5#5 := by intro hz;subst j;revert lo hi;decide
  have g6 : j ≠ 6#5 := by intro hz;subst j;revert lo hi;decide
  have g7 : j ≠ 7#5 := by intro hz;subst j;revert lo hi;decide
  have g8 : j ≠ 8#5 := by intro hz;subst j;revert lo hi;decide
  have g30 : j ≠ 30#5 := by intro hz;subst j;revert lo hi;decide
  simp [RegFile.write,g0,g2,g4,g5,g6,g7,g8,g30]
  simpa [State.readReg64,RegFile.read] using heldReg j lo hi

end Libp2p.ShellDrop.ARM64.Windows
