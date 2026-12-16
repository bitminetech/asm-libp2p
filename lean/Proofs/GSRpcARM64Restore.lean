import Proofs.GSRpcARM64Phase
namespace Libp2p.GSRpc.ARM64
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

theorem restoreRead (e : CallBoundary b s q) (j : Nat) (hj : j ≤ 8) :
    peek (result s q) (frame s+word j) = peek (spills s) (frame s+word j) := by
  have loc (a : Word) (h : AtByte (frame s+word j) 8 a) := stackRange (s:=s) (j:=j) (by omega) h
  rw [←doneEq]
  refine Eq.trans (freshWord (y:=arg s+8) (place q) ?_) ?_
  · exact fun a ha z => e.unaliased _ (.inl (loc a ha)) (requestRange (j:=8) (by decide) z)
  refine Eq.trans (kept (encodedOk e) ?_) (localLoad e loc)
  exact fun a ha z => e.disjoint _ z (loc a ha)

theorem pair (e : CallBoundary b s q) :
    peek (result s q) (frame s) = s.readReg64 .x29 ∧
    peek (result s q) (frame s+8) = s.readReg64 .lr := by
  have pop (j : Nat) (hj : j ≤ 8) :
      peek (result s q) (frame s+word j) =
        peek (poke (poke s.mem (frame s) (s.readReg64 .x29)) (frame s+8) (s.readReg64 .lr)) (frame s+word j) := by
    rw [restoreRead e j hj,spills]
    refine Eq.trans (freshWord (y:=frame s+24) (arg s) ?_) (freshWord (y:=frame s+16) (ptr s) ?_)
    · exact fun _ h => separateWords (p:=frame s) (i:=j) (j:=24) (by omega) (by decide) (by omega) h
    · exact fun _ h => separateWords (p:=frame s) (i:=j) (j:=16) (by omega) (by decide) (by omega) h
  refine ⟨?_,(pop 8 (by decide)).trans (readWordWrite _ _ _)⟩
  have fp := pop 0 (by decide)
  simp [word,GSAlloc.word] at fp
  refine fp.trans (Eq.trans (freshWord (y:=frame s+8) (s.readReg64 .lr) ?_) (readWordWrite _ _ _))
  intro a ha
  apply separateWords (p:=frame s) (i:=0) (j:=8) (by decide) (by decide) (by decide)
  simpa [word,GSAlloc.word] using ha

theorem finish (e : CallBoundary b s q) (h : Ready s t (b+192) (place q) (encoded s q)) :
    ∃ u, Segment b t (exitPhase b s) u ∧ Preserved s u ∧ ptr u = 0 ∧ u.mem = result s q := by
  obtain ⟨ip,live,stk,env,regs,ar,z,mem⟩ := h
  have st := finalOk e
  have im := loaded e (completeOk e)
  have im1 := loaded e st
  have done := doneEq s q

  have fp := (pair e).1
  have lr := (pair e).2
  have grant := ((completeOk e).2.2.1 _ _).trans (e.request 8 (by decide) (by decide)).2
  have r0 := st.2.1 _ _ (e.stack 0 (by decide)).1
  have r1 := st.2.1 _ _ (e.stack 8 (by decide)).1
  have sp := spAlignedOf ({s with sp := frame s} : State) (alignment e).1
  have live0 := e.running
  simp [word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6] at ip live stk env ar z mem im im1 done fp lr grant r0 r1 sp
  have other := env
  simp [ambient,stk,live,live0] at other
  let path : List (Fin 52) := [48, 49, 50, 51]
  have all : Located b t path ∧ trace b t path = exitPhase b s ∧
      Preserved s (roll b t path) ∧ ptr (roll b t path) = 0 ∧ (roll b t path).mem = result s q := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,GSAlloc.ARM64.carryFlag,
      word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,
      ip,live,stk,env,ar,z,mem,im,im1,done,fp,lr,grant,r0,r1,sp,ambient,other,Kept,Preserved,exitPhase,live0]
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

end Libp2p.GSRpc.ARM64
