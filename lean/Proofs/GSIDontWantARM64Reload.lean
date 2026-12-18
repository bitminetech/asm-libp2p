import Proofs.GSIDontWantARM64Spill
namespace Libp2p.GSIDontWant.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)

variable {cur cell count : Word} {x : Entry} {n : Nat}

theorem spillRead2 (s : State) (cur : Word) (n : Nat) (cell : Word) (m : Memory) :
    Memory.read64 (spilled s cur n cell m) (frame s+32) = word n := by
  unfold spilled
  refine Eq.trans (readLater (a:=frame s) 32 48 (by decide) (by decide) _) ?_
  refine Eq.trans (readLater (a:=frame s) 32 40 (by decide) (by decide) _) ?_
  exact readWordWrite _ _ _

theorem spillRead3 (s : State) (cur : Word) (n : Nat) (cell : Word) (m : Memory) :
    Memory.read64 (spilled s cur n cell m) (frame s+40) = cur := by
  unfold spilled
  refine Eq.trans (readLater (a:=frame s) 40 48 (by decide) (by decide) _) ?_
  exact readWordWrite _ _ _

theorem spillRead4 (s : State) (cur : Word) (n : Nat) (cell : Word) (m : Memory) :
    Memory.read64 (spilled s cur n cell m) (frame s+48) = cell := by
  unfold spilled
  exact readWordWrite _ _ _
theorem reload (e : CallBoundary b s q) (d : Live s t (b+176)) (mem : t.mem = m) (st : Stable (Rest s q) (saved s) m) {before : Memory} (fx : Stable (edits s q) (spilled s cur n cell before) m) :
    ∃ u, Part b s cur cell (restorePath) t u ∧ Live s u (b+196) ∧ u.mem = m ∧ ptr u = ptr s ∧ arg u = arg s ∧ u.readReg64 .x2 = word n ∧ u.readReg64 .x3 = cur ∧ u.readReg64 .x4 = cell := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have im := loaded e (allChanges st)
  have v0 := keep16 e st
  have g0 := (grantStack e st 16 (by decide)).1
  have v1 := keep24 e st
  have g1 := (grantStack e st 24 (by decide)).1
  have v2 := (retained e fx 32 (by decide)).trans (spillRead2 s cur n cell before)
  have g2 := (grantStack e st 32 (by decide)).1
  have v3 := (retained e fx 40 (by decide)).trans (spillRead3 s cur n cell before)
  have g3 := (grantStack e st 40 (by decide)).1
  have v4 := (retained e fx 48 (by decide)).trans (spillRead4 s cur n cell before)
  have g4 := (grantStack e st 48 (by decide)).1

  simp [State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a im v0 v1 g0 g1 v2 g2 v3 g3 v4 g4
  let path := restorePath
  have loc : Located b t path ∧ trace b t path = path.map (event b s cur cell) ∧
      (roll b t path).pc = (b+196) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = m ∧ ptr (roll b t path) = ptr s ∧ arg (roll b t path) = arg s ∧ (roll b t path).readReg64 .x2 = word n ∧ (roll b t path).readReg64 .x3 = cur ∧ (roll b t path).readReg64 .x4 = cell := by
    simp [path,restorePath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,v0,v1,g0,g1,v2,g2,v3,g3,v4,g4]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (restorePath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    simp [ambient,path,restorePath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,v0,v1,g0,g1,v2,g2,v3,g3,v4,g4]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),
      path,restorePath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,v0,v1,g0,g1,v2,g2,v3,g3,v4,g4]


end Libp2p.GSIDontWant.ARM64
