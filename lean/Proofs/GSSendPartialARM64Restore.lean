import Proofs.GSSendPartialARM64Body
namespace Libp2p.GSSendPartial.ARM64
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
theorem pair (e : CallBoundary b s q) (st : Closed s q (result b s q)) :
    peek (result b s q) (frame s) = s.readReg64 .x29 ∧
    peek (result b s q) (frame s+8) = s.readReg64 .lr := by
  have pop (j : Nat) (hj : j ≤ 8) :
      peek (result b s q) (frame s+word j) =
        peek (poke (poke s.mem (frame s) (s.readReg64 .x29)) (frame s+8) (s.readReg64 .lr)) (frame s+word j) := by
    refine Eq.trans (kept st (x:=frame s+word j) (fun x h z => z.elim (stackAway e j (by omega) h) (e.unaliased x (.inl (stackRange (by omega) h))))) ?_
    unfold spills
    refine (freshWord (x:=frame s+word j) (y:=frame s+32) (eventPtr s) ?_).trans ?_
    · exact fun _ h => apart (p:=frame s) (i:=j) (j:=32) (by omega) (by decide) (by omega) h
    refine Eq.trans (freshWord (y:=frame s+24) (arg s) ?_) (freshWord (y:=frame s+16) (ptr s) ?_)
    · exact fun _ h => apart (p:=frame s) (i:=j) (j:=24) (by omega) (by decide) (by omega) h
    · exact fun _ h => apart (p:=frame s) (i:=j) (j:=16) (by omega) (by decide) (by omega) h
  refine ⟨?_,(pop 8 (by decide)).trans (readWordWrite _ _ _)⟩
  have fp := pop 0 (by decide)
  simp [word,GSRpc.word,GSAlloc.word] at fp
  refine fp.trans (Eq.trans (freshWord (y:=frame s+8) (s.readReg64 .lr) ?_) (readWordWrite _ _ _))
  intro a ha
  apply apart (p:=frame s) (i:=0) (j:=8) (by decide) (by decide) (by decide)
  simpa [word,GSRpc.word,GSAlloc.word] using ha


theorem finish (e : CallBoundary b s q) (h : AtPC s t (b+232) (result b s q))
    (closed : Closed s q (result b s q)) :
    ∃ u, Segment b t (exitPhase b s) u ∧ Preserved s u ∧ ptr u = 0 ∧ u.mem = result b s q := by
  obtain ⟨ip,live,stk,env,regs,fp,mem⟩ := h
  have st := thenWrite (widen (spilled s) (Q:=footprint s q) (fun _ h => .inl (.inl h)))
    (widen closed (fun x z => z.elim (workInside s q x) (fun a => .inl (.inr (.inr a)))))
  have fp0 := (pair e closed).1
  have lr := (pair e closed).2
  have r0 := st.2.1 _ _ (e.stack 0 (by decide)).1
  have r1 := st.2.1 _ _ (e.stack 8 (by decide)).1
  have sp := spAlignedOf ({s with sp := frame s} : State) (alignment e).1
  have live0 := e.running
  have im := fullImage e st
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Kept] at ip live stk env fp mem im fp0 lr r0 r1 sp
  have same := env
  simp [ambient,stk,live,live0] at same
  let path : List (Fin 61) := [58, 59, 60]
  have all : Located b t path ∧ trace b t path = exitPhase b s ∧
      Preserved s (roll b t path) ∧ ptr (roll b t path) = 0 ∧ (roll b t path).mem = result b s q := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,GSAlloc.ARM64.carryFlag,
      word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,
      ip,live,stk,env,fp,mem,Kept,ambient,same,im,fp0,lr,r0,r1,sp,Preserved,exitPhase,live0]
    all_goals
      intro i hi
      by_cases z : i = 31#5
      · subst i; rfl
      by_cases x : i = 29#5
      · subst i; simp
      by_cases y : i = 30#5
      · subst i; simp
      have prev := regs i hi x y z
      simp [State.readReg64,RegFile.read,z] at prev
      simp [x,y,z,keepSmall hi 0#5 (by decide),prev]
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

end Libp2p.GSSendPartial.ARM64
