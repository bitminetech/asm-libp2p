import Proofs.ShellNonblockARM64Send
import Proofs.PeerEvictARM64Memory
import Models.ShellNonblockARM64Contract
namespace Libp2p.ShellNonblock.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u v : State} {m n : Memory} {prior mode : Bool} {rc err : BitVec 32} {last : Option (BitVec 32)}

theorem scratch (sent : Sent b s u) (reply : Reply u v rc err prior mode last) :
    Stable (Contains (frame s+16) 8) (saved s) v.mem := by
  rw [← sent.memory,← sent.output]
  exact ⟨reply.perms,reply.reads,reply.writes,reply.changes⟩

theorem restored (sent : Sent b s u) (reply : Reply u v rc err prior mode last)
    (i : Nat) (hi : i+8 ≤ 16) :
    v.mem.read64 (frame s + word i) = (saved s).read64 (frame s + word i) := by
  refine (scratch sent reply).read64 ?_
  intro j hj
  exact apart (i:=i) (j:=16) (p:=frame s) (by omega) (by decide) (.inl hi) ⟨⟨j,hj⟩,rfl⟩

theorem nativeFrame (sent : Sent b s u) (reply : Reply u v rc err prior mode last) :
    Stable (privateBytes s) s.mem v.mem :=
  thenWrite (saveOK s) (widen (scratch sent reply) (fun _ h => subrange 16 (by decide) h))

def success : List (Fin 15) := [9,10,11,12,13,14]
def failure : List (Fin 15) := [9,10,12,13,14]

theorem receive (e : Boundary b s) (sent : Sent b s u) (reply : Reply u v rc err prior mode last) :
    ∃ t, Segment b v (after b s rc) t ∧ Preserved s t ∧
      t.readReg64 .x0 = (reference prior rc err).status ∧ t.mem = v.mem := by
  have pc := reply.resume.trans sent.resume
  have live := reply.live
  have stack := reply.stack.trans sent.stack
  have outcome := reply.outcome
  have z := nativeFrame sent reply
  have im := loaded e z
  have al := spAlignedOf ({s with sp := frame s} : State) (geometry e)
  have r (i : Nat) (hi : i+8 ≤ 32) := z.2.1 _ _ (e.stack i hi).1
  have r0 := r 0 (by decide)
  have r1 := r 8 (by decide)
  obtain ⟨a0,a1⟩ := stackValues s
  have fp : v.mem.read64 (frame s) = s.readReg64 .x29 :=
    (by simpa only [show word 0 = 0#64 from rfl,BitVec.add_zero] using restored sent reply 0 (by decide) :
      v.mem.read64 (frame s) = (saved s).read64 (frame s)) |>.trans a0
  have lr := (restored sent reply 8 (by decide)).trans a1
  have keep (i : BitVec 5) (lo : 18 ≤ i.toNat) (hi : i.toNat ≤ 29) (m : i ≠ 29#5) :
      v.regs.regs i = s.regs.regs i := by
    have ne : i ≠ 31#5 := by intro hz;subst i;revert lo hi;decide
    simpa [State.readReg64,RegFile.read,ne] using (reply.keep.1 i lo hi).trans (sent.kept.1 i lo hi m)
  have vectors (i : BitVec 5) (lo : 8 ≤ i.toNat) (hi : i.toNat ≤ 15) :
      (v.readVReg128 i).setWidth 64 = (s.readVReg128 i).setWidth 64 := by
    rw [reply.keep.2.1 i lo hi]; simp [State.readVReg128,sent.kept.2.1]
  have tls := reply.keep.2.2.trans sent.kept.2.2
  have all : ∃ path, Located b v path ∧ trace b v path = after b s rc ∧
      Preserved s (roll b v path) ∧ (roll b v path).readReg64 .x0 = (reference prior rc err).status ∧
      (roll b v path).mem = v.mem := by
    by_cases h : rc = 0#32
    case' pos => refine ⟨success,?_⟩;skip
    case' neg => refine ⟨failure,?_⟩;skip
    all_goals
      simp [h,word,frame,field,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1] at al pc stack outcome r0 r1 fp lr
      simp [success,failure,after,Preserved,Kept,reference,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,word,frame,field,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,
        h,pc,stack,outcome,live,im,r0,r1,al,fp,lr,tls]
    all_goals
      refine ⟨?_,by simpa [State.readVReg128] using vectors⟩
      intro i lo hi
      have h0 : i ≠ 0#5 := by intro hz;subst i;revert lo hi;decide
      have h9 : i ≠ 9#5 := by intro hz;subst i;revert lo hi;decide
      have h10 : i ≠ 10#5 := by intro hz;subst i;revert lo hi;decide
      have h30 : i ≠ 30#5 := by intro hz;subst i;revert lo hi;decide
      by_cases d : i = 29#5
      · subst i;simp [RegFile.write]
      simp [RegFile.write,h0,h9,h30,d,keep i lo hi d]
  obtain ⟨path,loc,tr,out⟩ := all
  exact ⟨_,tr ▸ loc.run,out⟩

end Libp2p.ShellNonblock.ARM64
