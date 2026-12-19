import Proofs.MeshRemoveARM64Data
namespace Libp2p.MeshRemove.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open SeenFind (AtByte)


theorem finish {v : State} (e : CallBoundary b s q) (h : Entered b s t)
    (abi : ScoreMeshLeave.ARM64.ABI t v)
    (zero : ptr v = 0) (mem : v.mem = ScoreMeshLeave.ARM64.result t q.departure)
    (fpsr : ScoreMeshLeave.ARM64.FlagsResult t v q.departure) :
    ∃ u, Segment b v (after b s) u ∧ ABI s u ∧ ptr u = 0 ∧
      u.mem = result s q ∧ u.fpsr = ScoreMeshLeave.ARM64.finalFlags s.fpsr q.departure := by
  obtain ⟨ip,stk,live,env,reg,vec⟩ := abi
  rw [h.link] at ip
  rw [h.stk] at stk
  rw [h.running] at live
  have vv (i : BitVec 5) (a : i ≠ 0) (d : i ≠ 1) :
      v.readVReg128 i = s.readVReg128 i := (vec i a d).trans (h.vec i)
  have regs (i : BitVec 5) (hi : 16 ≤ i.toNat) (a : i ≠ 29#5) (d : i ≠ 30#5) :
      v.readReg64 (.gpr i) = s.readReg64 (.gpr i) := (reg i hi).trans (h.regs i hi a d)
  have same := env.trans h.saved
  have running := e.running
  simp [ScoreMeshLeave.ARM64.retained,ambient,stk,live,running] at same
  have flags : v.fpsr = ScoreMeshLeave.ARM64.finalFlags s.fpsr q.departure := h.flags ▸ fpsr
  have out : v.mem = scored s q := by
    have p : t.readReg64 .x0 = ptr s := h.cell
    simpa only [ScoreMeshLeave.ARM64.result,scored,h.mem,p] using mem
  have c := pop2 e (phase1 s q)
  have d := pop3 e (phase1 s q)
  have f := pop0 e (phase3 s q)
  have l := pop1 e (phase3 s q)
  have h1 := full (phase1 s q)
  have h2 := full (phase2 s q)
  have h3 := full (phase3 s q)
  have a1 := loaded e h1
  have a2 := loaded e h2
  have a3 := loaded e h3
  have r2 := h1.2.1 _ _ (e.stack 16 (by decide)).1
  have r3 := h1.2.1 _ _ (e.stack 24 (by decide)).1
  have r0 := h3.2.1 _ _ (e.stack 0 (by decide)).1
  have r1 := h3.2.1 _ _ (e.stack 8 (by decide)).1
  have rm := h1.2.1 _ _ e.member
  have wm := (h1.2.2.1 _ _).trans e.writeMember
  have rc := h2.2.1 _ _ e.readCount
  have wc := (h2.2.2.1 _ _).trans e.writeCount
  have member := memberRead e
  have mesh := countRead e
  have sp := spAlignedOf ({s with sp := frame s} : State) (alignment e)
  have equation : result s q = (cleared s q).write64 (count s) (q.mesh-1) := rfl
  simp [word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,equation,cleared,remaining,count] at zero ip live stk out c d f l a1 a2 a3 r2 r3 r0 r1 rm wm rc wc member mesh sp
  let path : List (Fin 13) := [4,5,6,7,8,9,10,11,12]
  have all : Located b v path ∧ trace b v path = after b s ∧
      ABI s (roll b v path) ∧ ptr (roll b v path) = 0 ∧
      (roll b v path).mem = result s q ∧
      (roll b v path).fpsr = ScoreMeshLeave.ARM64.finalFlags s.fpsr q.departure := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,
      word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,after,ABI,ScoreMeshLeave.ARM64.ABI,ScoreMeshLeave.ARM64.retained,ambient,
      equation,cleared,remaining,count,zero,ip,live,stk,out,c,d,f,l,a1,a2,a3,r2,r3,r0,r1,rm,wm,rc,wc,
      member,mesh,sp,running,same,flags,State.readVReg128]
    refine ⟨?_,vv⟩
    all_goals
      intro i hi
      by_cases x : i = 29#5
      · subst i; simp
      by_cases y : i = 30#5
      · subst i; simp
      have prev := regs i hi x y
      simp [State.readReg64,RegFile.read] at prev
      simp [x,y,keepSmall hi 2#5 (by decide),keepSmall hi 3#5 (by decide),keepSmall hi 4#5 (by decide),prev]
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

end Libp2p.MeshRemove.ARM64
