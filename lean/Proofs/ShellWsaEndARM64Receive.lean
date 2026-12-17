import Proofs.ShellWsaEndARM64Send
import Proofs.PeerEvictARM64Memory
import Models.ShellWsaEndARM64Contract
namespace Libp2p.ShellWsaEnd.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u v : State} {m n : Memory} {refs more : Nat} {rc : BitVec 32}

def result (s v : State) (rc : BitVec 32) :=
  if rc = 0 then v.mem.write64 (field s) 0 else v.mem

theorem restored (e : Boundary b s) (sent : Sent b s u) (reply : Reply u v rc refs more)
    (i : Nat) (hi : i+8 ≤ 32) :
    (result s v rc).read64 (frame s + word i) = (saved s).read64 (frame s + word i) := by
  have ok := congrArg (fun mem : Memory => mem.read64 (frame s + word i)) (reply.changes.trans sent.memory)
  unfold result
  split
  · have same := (Stable.refl (Contains (field s) 8) v.mem).word
      (p:=field s) (v:=0) (fun _ a => a)
    refine Eq.trans (same.read64 ?_) ok
    intro j hj
    exact frameSep e (subrange i hi ⟨⟨j,hj⟩,rfl⟩)
  · exact ok

theorem temp (sent : Sent b s u) (reply : Reply u v rc refs more) :
    Stable (privateBytes s) s.mem v.mem :=
  by rw [reply.changes,sent.memory];exact saveOK s

theorem finalFrame (sent : Sent b s u) (reply : Reply u v rc refs more) :
    Stable (owned s) s.mem (result s v rc) := by
  have z := widen (temp sent reply) (Q:=owned s) (fun _ h => .inl h)
  unfold result
  split
  · exact z.word (fun _ h => .inr h)
  · exact z

def success : List (Fin 15) := [7,8,9,10,11,12,13,14]
def failure : List (Fin 15) := [7,8,11,12,13,14]

theorem receive (e : Boundary b s) (sent : Sent b s u) (reply : Reply u v rc refs more) :
    ∃ t, Segment b v (after b s rc) t ∧ Preserved s t ∧
      t.readReg64 .x0 = (reference refs rc).status ∧ t.mem = result s v rc := by
  have pc := reply.resume.trans sent.resume
  have live := reply.live
  have stack := reply.stack.trans sent.stack
  have arg := (reply.keep.1 19 (by decide) (by decide)).trans sent.context
  have outcome := reply.outcome
  have z := temp sent reply
  have im := loaded e (widen z (fun _ h => .inl h))
  have im' := loaded e (finalFrame sent reply)
  have w := (z.2.2.1 _ _).trans e.fieldW
  have al := spAlignedOf ({s with sp := frame s} : State) (geometry e)
  have r (i : Nat) (hi : i+8 ≤ 32) := (finalFrame sent reply).2.1 _ _ (e.stack i hi).1
  have r0 := r 0 (by decide)
  have r1 := r 8 (by decide)
  have r2 := r 16 (by decide)
  have r3 := r 24 (by decide)
  obtain ⟨a0,a1,a2,a3⟩ := stackValues s
  have fp : (result s v rc).read64 (frame s) = s.readReg64 .x29 :=
    (by simpa only [show word 0 = 0#64 from rfl,BitVec.add_zero] using restored e sent reply 0 (by decide) :
      (result s v rc).read64 (frame s) = (saved s).read64 (frame s)) |>.trans a0
  have lr := (restored e sent reply 8 (by decide)).trans a1
  have x19 := (restored e sent reply 16 (by decide)).trans a2
  have x20 := (restored e sent reply 24 (by decide)).trans a3
  have keep (i : BitVec 5) (lo : 18 ≤ i.toNat) (hi : i.toNat ≤ 29) (n : i ≠ 19#5) (m : i ≠ 29#5) :
      v.regs.regs i = s.regs.regs i := by
    have ne : i ≠ 31#5 := by intro hz;subst i;revert lo hi;decide
    simpa [State.readReg64,RegFile.read,ne] using (reply.keep.1 i lo hi).trans (sent.kept.1 i lo hi n m)
  have vectors (i : BitVec 5) (lo : 8 ≤ i.toNat) (hi : i.toNat ≤ 15) :
      (v.readVReg128 i).setWidth 64 = (s.readVReg128 i).setWidth 64 := by
    rw [reply.keep.2.1 i lo hi]; simp [State.readVReg128,sent.kept.2.1]
  have tls := reply.keep.2.2.trans sent.kept.2.2
  have all : ∃ path, Located b v path ∧ trace b v path = after b s rc ∧
      Preserved s (roll b v path) ∧ (roll b v path).readReg64 .x0 = (reference refs rc).status ∧
      (roll b v path).mem = result s v rc := by
    by_cases h : rc = 0#32
    case' pos => refine ⟨success,?_⟩;skip
    case' neg => refine ⟨failure,?_⟩;skip
    all_goals
      simp [result,h,word,frame,field,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1] at al w pc stack arg outcome im' r0 r1 r2 r3 fp lr x19 x20
      simp [success,failure,after,exitTrace,Preserved,Kept,result,reference,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,word,frame,field,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,
        h,pc,stack,arg,outcome,live,im,im',r0,r1,r2,r3,al,w,fp,lr,x19,x20,tls]
    all_goals
      refine ⟨?_,by simpa [State.readVReg128] using vectors⟩
      intro i lo hi
      have h0 : i ≠ 0#5 := by intro hz;subst i;revert lo hi;decide
      have h9 : i ≠ 9#5 := by intro hz;subst i;revert lo hi;decide
      have h10 : i ≠ 10#5 := by intro hz;subst i;revert lo hi;decide
      have h30 : i ≠ 30#5 := by intro hz;subst i;revert lo hi;decide
      by_cases a : i = 19#5
      · subst i;simp [RegFile.write]
      by_cases d : i = 29#5
      · subst i;simp [RegFile.write]
      by_cases j : i = 20#5
      · subst i;simp [RegFile.write]
      simp [RegFile.write,h0,h9,h10,h30,a,d,j,keep i lo hi a d]
  obtain ⟨path,loc,tr,out⟩ := all
  exact ⟨_,tr ▸ loc.run,out⟩

def inactive : List (Fin 15) := [0,1,2,3,4,5,10,11,12,13,14]

theorem skip (e : Boundary b s) (h : initial s = 0) :
    ∃ t, Segment b s (skipped b s) t ∧ Preserved s t ∧ t.readReg64 .x0 = 0 ∧ t.mem = saved s := by
  have g := geometry e
  have al := spAlignedOf s e.stackAlignment
  have sp := spAlignedOf ({s with sp := frame s} : State) g
  have im := loaded e (widen (pairOK s) (fun _ h => .inl h))
  have im' := loaded e (widen (saveOK s) (fun _ h => .inl h))
  have g0 := (e.stack 0 (by decide)).2
  have g1 := (e.stack 8 (by decide)).2
  have g2 := ((pairOK s).2.2.1 _ _).trans (e.stack 16 (by decide)).2
  have g3 := ((pairOK s).2.2.1 _ _).trans (e.stack 24 (by decide)).2
  have g4 := (saveOK s).2.1 _ _ e.fieldR
  have state := (getField e).trans h
  have r (i : Nat) (hi : i+8 ≤ 32) := (saveOK s).2.1 _ _ (e.stack i hi).1
  have r0 := r 0 (by decide)
  have r1 := r 8 (by decide)
  have r2 := r 16 (by decide)
  have r3 := r 24 (by decide)
  obtain ⟨fp,lr,x19,x20⟩ := stackValues s
  simp [saved,savedPair,word,frame,field,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1] at al sp im im' g0 g1 g2 g3 g4 state r0 r1 r2 r3 fp lr x19 x20
  have all : Located b s inactive ∧ trace b s inactive = skipped b s ∧
      Preserved s (roll b s inactive) ∧ (roll b s inactive).readReg64 .x0 = 0 ∧
      (roll b s inactive).mem = saved s := by
    simp [inactive,State.readVReg128,skipped,prefixTrace,exitTrace,Preserved,Kept,saved,savedPair,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,word,frame,field,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,
      e.code,e.start,e.running,im,im',g0,g1,g2,g3,g4,state,al,sp,r0,r1,r2,r3,fp,lr,x19,x20]
    intro i lo hi
    have h0 : i ≠ 0#5 := by intro hz;subst i;revert lo hi;decide
    have h9 : i ≠ 9#5 := by intro hz;subst i;revert lo hi;decide
    have h30 : i ≠ 30#5 := by intro hz;subst i;revert lo hi;decide
    by_cases a : i = 19#5
    · subst i;simp [RegFile.write]
    by_cases d : i = 29#5
    · subst i;simp [RegFile.write]
    by_cases j : i = 20#5
    · subst i;simp [RegFile.write]
    simp [RegFile.write,h0,h9,h30,a,d,j]
  obtain ⟨loc,tr,out⟩ := all
  exact ⟨_,tr ▸ loc.run,out⟩

end Libp2p.ShellWsaEnd.ARM64
