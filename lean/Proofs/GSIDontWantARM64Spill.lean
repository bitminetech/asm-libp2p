import Proofs.GSIDontWantARM64Return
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
theorem innerWord {v : Word} (s : State) (i : Nat) (h : i+8 ≤ 48)
    (ha : Contains (frame s+word (32 + i)) 8 v) : Contains (frame s+32) 48 v := by
  rw [word,BitVec.ofNat_add,← BitVec.add_assoc] at ha
  exact subrange i h ha

theorem editsSlot (s : State) (q : Request) (v : Word) (h : Contains (arg s+48+40) 8 v) :
    edits s q v := .inr (.inl (subrange 40 (by decide) h))

theorem savedAfter (s : State) (q : Request) (cur : Word) (n : Nat) (cell : Word) (m : Memory) :
    Stable (edits s q) (spilled s cur n cell m) (passed b s cur n cell m) :=
  (Stable.refl _ _).word (editsSlot s q)

theorem retained {n' : Memory} (e : CallBoundary b s q) (st : Stable (edits s q) m n')
    (j : Nat) (hj : j+8 ≤ 80) :
    Memory.read64 n' (frame s+word j) = Memory.read64 m (frame s+word j) := by
  apply st.read64
  intro k hk hit
  exact e.reserved _ (frameWord s j hj ⟨⟨k,hk⟩,rfl⟩) hit

theorem spill1 (_cur : Word) (n : Nat) (_cell : Word) (st : Stable (Rest s q) (saved s) m) :
    Stable (Rest s q) (saved s) (Memory.write64 m (frame s+32) (word n)) :=
  st.word (fun _ h => .inl (innerWord s 0 (by decide) h))

theorem spill2 (cur : Word) (n : Nat) (cell : Word) (st : Stable (Rest s q) (saved s) m) :
    Stable (Rest s q) (saved s) (Memory.write64 (Memory.write64 m (frame s+32) (word n)) (frame s+40) cur) :=
  (spill1 cur n cell st).word (fun _ h => .inl (innerWord s 8 (by decide) h))

theorem spill3 (cur : Word) (n : Nat) (cell : Word) (st : Stable (Rest s q) (saved s) m) :
    Stable (Rest s q) (saved s) (Memory.write64 (Memory.write64 (Memory.write64 m (frame s+32) (word n)) (frame s+40) cur) (frame s+48) cell) :=
  (spill2 cur n cell st).word (fun _ h => .inl (innerWord s 16 (by decide) h))

theorem submittedSafe (b : Word) (cur : Word) (n : Nat) (cell : Word)
    (st : Stable (Rest s q) (saved s) m) :
    Stable (Rest s q) (saved s) (passed b s cur n cell m) :=
  thenWrite (spill3 cur n cell st) (widen (savedAfter s q cur n cell m) (fun _ h => .inr h))

def Held (s u : State) :=
  u.readReg64 .x29 = frame s ∧ ambient u = ambient {s with sp := frame s} ∧ Kept s u

theorem sendArgs (e : CallBoundary b s q) (d : Live s t (b+152)) (mem : t.mem = m) (st : Stable (Rest s q) (saved s) m) (p : ptr t = ptr s) (src : arg t = arg s) (num : t.readReg64 .x2 = word n) (ix : t.readReg64 .x3 = cur) (loc : t.readReg64 .x4 = cell) :
    ∃ u, Part b s cur cell (sendPath) t u ∧ Live s u (b-65664) ∧ u.mem = passed b s cur n cell m ∧ ptr u = ptr s ∧ arg u = arg s+48 ∧ u.readReg64 .lr = b+176 := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have im := loaded e (allChanges st)
  have s1 := spill1 cur n cell st
  have im1 := loaded e (allChanges s1)
  have w0 := (grantStack e st 32 (by decide)).2
  have s2 := spill2 cur n cell st
  have im2 := loaded e (allChanges s2)
  have w1 := (grantStack e s1 40 (by decide)).2
  have s3 := spill3 cur n cell st
  have im3 := loaded e (allChanges s3)
  have w2 := (grantStack e s2 48 (by decide)).2
  have dest := (allChanges s3).2.2.1 _ _ |>.trans e.destW
  have s4 : Stable (Rest s q) (saved s) (prepared s cur n cell m) :=
    s3.word (fun _ h => .inr (editsSlot s q _ h))
  have im4 := loaded e (allChanges s4)

  simp [prepared,spilled,State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a im p src num ix loc im1 w0 im2 w1 im3 w2 dest im4
  let path := sendPath
  have loc : Located b t path ∧ trace b t path = path.map (event b s cur cell) ∧
      (roll b t path).pc = (b-65664) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = passed b s cur n cell m ∧ ptr (roll b t path) = ptr s ∧ arg (roll b t path) = arg s+48 ∧ (roll b t path).readReg64 .lr = b+176 := by
    simp [path,sendPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,p,src,num,ix,loc,im1,w0,im2,w1,im3,w2,dest,im4,passed,prepared,spilled]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (sendPath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    simp [ambient,path,sendPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,p,src,num,ix,loc,im1,w0,im2,w1,im3,w2,dest,im4,passed,prepared,spilled]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),
      path,sendPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,p,src,num,ix,loc,im1,w0,im2,w1,im3,w2,dest,im4,passed,prepared,spilled]


end Libp2p.GSIDontWant.ARM64
