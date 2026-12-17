import Proofs.ShellDropARM64LinuxTake
namespace Libp2p.ShellDrop.ARM64.Linux
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory} {l : Lease} {q : Request}
open ShellConnEvent

theorem deny (e : Boundary b s l q)
    (ip : v.pc = b+112) (alive : v.status = .Running) (held : Retained s v)
    (stk : v.sp = frame s) (endMem : FinalMemory s q v.mem)
    (lr : v.readReg64 .lr = s.readReg64 .lr) :
    ∃ t, Single b v (denyTrace b s) t ∧ Preserved s t ∧
      t.readReg64 .x0 = 1 ∧ t.mem = v.mem := by
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128] at reg vec
  unfold FinalMemory at endMem
  have st : Stable (owned s q) s.mem v.mem := by rw [endMem]; exact resultOK e
  have im := loaded e st
  simp [entry,events,errorPtr,frame,api,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1] at ip stk lr
  apply execute (xs:=denyPath)
  simp [Preserved,Kept,denyPath,denyTrace,Retained,State.readVReg128,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,entry,events,errorPtr,frame,api,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,
    im,alive,tp,ip,stk,lr]
  refine ⟨?_,vec⟩
  intro j lo hi
  have g0 : j ≠ 0#5 := by intro hz;subst j;revert lo hi;decide
  simp [RegFile.write,g0]
  exact reg j lo hi

theorem done (e : Boundary b s l q)
    (ip : v.pc = b+104) (alive : v.status = .Running) (held : Retained s v)
    (stk : v.sp = frame s) (endMem : FinalMemory s q v.mem)
    (lr : v.readReg64 .lr = s.readReg64 .lr) :
    ∃ t, Single b v (doneTrace b s) t ∧ Preserved s t ∧
      t.readReg64 .x0 = 0 ∧ t.mem = v.mem := by
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128] at reg vec
  unfold FinalMemory at endMem
  have st : Stable (owned s q) s.mem v.mem := by rw [endMem]; exact resultOK e
  have im := loaded e st
  simp [entry,events,errorPtr,frame,api,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1] at ip stk lr
  apply execute (xs:=donePath)
  simp [Preserved,Kept,donePath,doneTrace,Retained,State.readVReg128,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,entry,events,errorPtr,frame,api,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,
    im,alive,tp,ip,stk,lr]
  refine ⟨?_,vec⟩
  intro j lo hi
  have g0 : j ≠ 0#5 := by intro hz;subst j;revert lo hi;decide
  simp [RegFile.write,g0]
  exact reg j lo hi

end Libp2p.ShellDrop.ARM64.Linux
