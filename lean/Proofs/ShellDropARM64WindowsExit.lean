import Proofs.ShellDropARM64WindowsTake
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

theorem geometry (e : Boundary b s l q) :
    (frame s).toNat % 16 = 0 := by
  have h := e.stackExtent
  have m := e.stackAlignment
  rw [frame,BitVec.toNat_sub_of_le (by rw [BitVec.le_def];change 16 ≤ _;omega)]
  change (s.sp.toNat - 16) % 16 = 0
  omega


theorem deny (e : Boundary b s l q)
    (ip : v.pc = b+116) (alive : v.status = .Running) (held : Retained s v)
    (stk : v.sp = frame s) (endMem : FinalMemory s q v.mem)
    :
    ∃ t, Single b v (denyTrace b s) t ∧ Preserved s t ∧
      t.readReg64 .x0 = 1 ∧ t.mem = v.mem := by
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128] at reg vec
  unfold FinalMemory at endMem
  have st : Stable (owned s q) s.mem v.mem := by rw [endMem]; exact resultOK e
  have im := loaded e st
  have al := PeerEvict.ARM64.spAlignedOf ({s with sp := frame s} : State) (geometry e)
  have r0 := st.2.1 _ _ (e.stack 0 (by decide)).1
  have r1 := st.2.1 _ _ (e.stack 8 (by decide)).1
  have vals := retainedFrame e
  rw [← endMem] at vals
  obtain ⟨fp,lr⟩ := vals
  simp [entry,events,errorPtr,frame,api,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,saved] at ip stk al r0 r1 fp lr
  apply execute (xs:=denyPath)
  simp [Preserved,Kept,denyPath,denyTrace,Retained,State.readVReg128,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,entry,events,errorPtr,frame,api,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,saved,
    im,alive,tp,ip,stk,al,r0,r1,fp,lr]
  refine ⟨?_,vec⟩
  intro i lo hi
  by_cases h29 : i = 29#5
  · subst i; simp
  have lt : i.toNat ≤ 28 := by
    have ne : i.toNat ≠ 29 := by
      intro eq
      exact h29 (BitVec.eq_of_toNat_eq eq)
    omega
  have h30 : i ≠ 30#5 := by intro hz;subst i;revert hi;decide
  have h0 : i ≠ 0#5 := by intro hz;subst i;revert lo;decide
  simp [RegFile.write,h29,h30,h0,reg i lo lt]


theorem done (e : Boundary b s l q)
    (ip : v.pc = b+108) (alive : v.status = .Running) (held : Retained s v)
    (stk : v.sp = frame s) (endMem : FinalMemory s q v.mem)
    :
    ∃ t, Single b v (doneTrace b s) t ∧ Preserved s t ∧
      t.readReg64 .x0 = 0 ∧ t.mem = v.mem := by
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128] at reg vec
  unfold FinalMemory at endMem
  have st : Stable (owned s q) s.mem v.mem := by rw [endMem]; exact resultOK e
  have im := loaded e st
  have al := PeerEvict.ARM64.spAlignedOf ({s with sp := frame s} : State) (geometry e)
  have r0 := st.2.1 _ _ (e.stack 0 (by decide)).1
  have r1 := st.2.1 _ _ (e.stack 8 (by decide)).1
  have vals := retainedFrame e
  rw [← endMem] at vals
  obtain ⟨fp,lr⟩ := vals
  simp [entry,events,errorPtr,frame,api,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,saved] at ip stk al r0 r1 fp lr
  apply execute (xs:=donePath)
  simp [Preserved,Kept,donePath,doneTrace,Retained,State.readVReg128,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,entry,events,errorPtr,frame,api,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,saved,
    im,alive,tp,ip,stk,al,r0,r1,fp,lr]
  refine ⟨?_,vec⟩
  intro i lo hi
  by_cases h29 : i = 29#5
  · subst i; simp
  have lt : i.toNat ≤ 28 := by
    have ne : i.toNat ≠ 29 := by
      intro eq
      exact h29 (BitVec.eq_of_toNat_eq eq)
    omega
  have h30 : i ≠ 30#5 := by intro hz;subst i;revert hi;decide
  have h0 : i ≠ 0#5 := by intro hz;subst i;revert lo;decide
  simp [RegFile.write,h29,h30,h0,reg i lo lt]

end Libp2p.ShellDrop.ARM64.Windows
