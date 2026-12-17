import Proofs.ShellPollWindowsARM64Delay
import Proofs.PeerEvictARM64Memory
import Models.ShellPollWindowsARM64Contract
namespace Libp2p.ShellPollWindows.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u v : State} {m n : Memory} {rc : BitVec 32}

def direct : List (Fin 16) := [6,10,11,12,13,14,15]
def delayed : List (Fin 16) := [9,10,11,12,13,14,15]

def result (s v : State) (rc : BitVec 32) :=
  v.mem.write64 (output s) (reference (initial s) rc).ready

theorem resultFrame (h : Returned s v) (rc : BitVec 32) :
    Stable (owned s) s.mem (result s v rc) :=
  h.frameOK.word (fun _ hit => .inr (.inr hit))

theorem restored (h : Returned s v) (e : Boundary b s) (rc : BitVec 32)
    (i : Nat) (hi : i+8 ≤ 32) :
    (result s v rc).read64 (frame s+word i) = (saved s).read64 (frame s+word i) := by
  have st : Stable (Contains (output s) 8) v.mem (result s v rc) :=
    (Stable.refl _ _).word (fun _ hp => hp)
  refine Eq.trans (st.read64 ?_) (h.slot e i hi)
  intro j hj hp
  exact (e.outFree _ hp).1 (subrange i hi ⟨⟨j,hj⟩,rfl⟩)

theorem receive (e : Boundary b s) (h : Returned s v)
    (route : if rc.getLsbD 31 then v.pc = b+36 else
      v.pc = b+24 ∧ (v.readReg64 .x0).setWidth 32 = rc) :
    ∃ t, Segment b v (after b s (rc.getLsbD 31)) t ∧ Preserved s t ∧
      t.readReg64 .x0 = 0 ∧ t.mem = result s v rc := by
  have im := loaded e h.frameOK
  have im' := loaded e (resultFrame h rc)
  have w := (h.frameOK.2.2.1 _ _).trans e.outW
  have rp := h.frameOK.2.1 _ _ (e.stack 24 (by decide)).1
  have r0 := (resultFrame h rc).2.1 _ _ (e.stack 0 (by decide)).1
  have r1 := (resultFrame h rc).2.1 _ _ (e.stack 8 (by decide)).1
  have al := spAlignedOf ({s with sp := frame s} : State) (geometry e)
  have stack := h.stack
  have live := h.live
  obtain ⟨a0,a1,_,a3⟩ := stackValues s
  have out := (h.slot e 24 (by decide)).trans a3
  have fp : (result s v rc).read64 (frame s) = s.readReg64 .x29 :=
    (by simpa only [show word 0 = 0#64 from rfl,BitVec.add_zero] using restored h e rc 0 (by decide) :
      (result s v rc).read64 (frame s) = (saved s).read64 (frame s)) |>.trans a0
  have lr := (restored h e rc 8 (by decide)).trans a1
  have all : ∃ path, Located b v path ∧ trace b v path = after b s (rc.getLsbD 31) ∧
      Preserved s (roll b v path) ∧ (roll b v path).readReg64 .x0 = 0 ∧
      (roll b v path).mem = result s v rc := by
    cases neg : rc.getLsbD 31
    case' false =>
      simp only [neg,Bool.false_eq_true,if_false] at route
      obtain ⟨pc,outcome⟩ := route
      have bit : (v.readReg64 .x0)[31] = false := (testBit v outcome).trans neg
      simp [word,frame,countPtr,timeoutPtr,output,request,initial,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1] at bit outcome
      refine ⟨direct,?_⟩
    case' true =>
      simp only [neg,if_true] at route
      have pc := route
      refine ⟨delayed,?_⟩
    all_goals
      have z : rc[31] = _ := neg
      simp [result,reference,z,word,frame,countPtr,timeoutPtr,output,request,initial,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1] at al pc stack out fp lr im' w rp r0 r1

    all_goals
      simp [direct,delayed,after,Preserved,Kept,result,reference,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,word,frame,countPtr,timeoutPtr,output,request,initial,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,
        z,pc,stack,out,live,im,im',rp,r0,r1,al,w,fp,lr,h.tls, *]
    all_goals
      refine ⟨?_,by simpa [State.readVReg128] using h.vectors⟩
      intro i lo hi
      have h0 : i ≠ 0#5 := by intro hz;subst i;revert lo hi;decide
      have h9 : i ≠ 9#5 := by intro hz;subst i;revert lo hi;decide
      have h30 : i ≠ 30#5 := by intro hz;subst i;revert lo hi;decide
      by_cases d : i = 29#5
      · subst i;simp [RegFile.write]
      simp [RegFile.write,h0,h9,h30,d,h.gprs i lo hi d]
  obtain ⟨path,loc,tr,outcome⟩ := all
  exact ⟨_,tr ▸ loc.run,outcome⟩

end Libp2p.ShellPollWindows.ARM64
