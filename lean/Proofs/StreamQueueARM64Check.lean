import Proofs.StreamQueueARM64Saved
namespace Libp2p.StreamQueue.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}



def Ready (b : Word) (s t : State) (q : Request) :=
  Fixed s t ∧ t.pc = b+44 ∧ t.mem = postAlloc b s q ∧
  ptr t = ptr s ∧ arg t = arg s ∧ src t = src s ∧ t.readReg64 .x3 = q.offset

theorem ready (e : CallBoundary b s q) (nz : q.offset ≠ 0)
    (h : AfterAlloc b s t q) :
    ∃ u, Segment b t (checkTrace b s) u ∧ Ready b s u q := by
  obtain ⟨⟨live,sp,am,regs⟩,pc,mem⟩ := h
  have st := allocStable e.valid b s
  have im := loaded e (widenBefore st)
  obtain ⟨v0,v1,v2⟩ := stackWords e
  have val := offsetRead e
  change q.offset ≠ 0#64 at nz
  have al := spAlignedOf t (by rw [sp]; exact frameAligned e)
  have rd0 := st.2.1 _ _ (e.stack 2 (by decide)).1
  have rd1 := st.2.1 _ _ (e.stack 3 (by decide)).1
  have rd2 := st.2.1 _ _ (e.stack 4 (by decide)).1
  have rd3 := st.2.1 _ _ e.offsetR
  simp [ptr,arg,src,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,
    State.spAligned,sp,word,BitVec.add_assoc] at v0 v1 v2 al rd0 rd1 rd2 rd3 val
  let xs : List (Fin 38) := [7, 8, 9, 10]
  have check : Located b t xs ∧ trace b t xs = checkTrace b s ∧
      Ready b s (roll b t xs) q := by
    simp (config := {decide := true}) [xs,trace,Located,roll,scalar,r64,address,accesses,instructions,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.spAligned,RegFile.read,RegFile.write,Reg.lr,Reg.x29,allowed,Fixed,Kept,State.setPState,
      ptr,arg,src,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,extendVal,
      BitVec.sub_eq_add_neg,BitVec.add_assoc,pc,sp,live,im,
      Ready,checkTrace,failTrace,mem,v0,v1,v2,val,nz,al,rd0,rd1,rd2,rd3]
    constructor
    · simp [ambient,sp,live] at am ⊢
      exact am
    intro i hi a d
    have g := regs i hi a d
    simpa [State.readReg64,RegFile.read,smallReg (j:=0#5) hi (by decide),smallReg (j:=1#5) hi (by decide),smallReg (j:=2#5) hi (by decide),smallReg (j:=3#5) hi (by decide),smallReg (j:=4#5) hi (by decide),smallReg (j:=5#5) hi (by decide),smallReg (j:=6#5) hi (by decide),smallReg (j:=7#5) hi (by decide),d] using g
  obtain ⟨loc,tr,ready⟩ := check
  have run := loc.run
  rw [tr] at run
  exact ⟨_,run,ready⟩

theorem failed (e : CallBoundary b s q) (len : q.count ≠ 0) (zero : q.offset = 0)
    (h : AfterAlloc b s t q) :
    ∃ u, Segment b t ((checkTrace b s ++ failTrace b)) u ∧ Resume b s u q := by
  obtain ⟨⟨live,sp,am,regs⟩,pc,mem⟩ := h
  have st := allocStable e.valid b s
  have im := loaded e (widenBefore st)
  obtain ⟨v0,v1,v2⟩ := stackWords e
  have val := offsetRead e
  change q.offset = 0#64 at zero
  have al := spAlignedOf t (by rw [sp]; exact frameAligned e)
  have rd0 := st.2.1 _ _ (e.stack 2 (by decide)).1
  have rd1 := st.2.1 _ _ (e.stack 3 (by decide)).1
  have rd2 := st.2.1 _ _ (e.stack 4 (by decide)).1
  have rd3 := st.2.1 _ _ e.offsetR
  simp [ptr,arg,src,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,
    State.spAligned,sp,word,BitVec.add_assoc] at v0 v1 v2 al rd0 rd1 rd2 rd3 val
  let xs : List (Fin 38) := [7, 8, 9, 10, 35]
  have check : Located b t xs ∧ trace b t xs = (checkTrace b s ++ failTrace b) ∧
      Fixed s (roll b t xs) ∧ (roll b t xs).pc = b+144 ∧ ptr (roll b t xs) = 1 ∧ (roll b t xs).mem = postAlloc b s q := by
    simp (config := {decide := true}) [xs,trace,Located,roll,scalar,r64,address,accesses,instructions,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.spAligned,RegFile.read,RegFile.write,Reg.lr,Reg.x29,allowed,Fixed,Kept,State.setPState,
      ptr,arg,src,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,extendVal,
      BitVec.sub_eq_add_neg,BitVec.add_assoc,pc,sp,live,im,
      Ready,checkTrace,failTrace,mem,v0,v1,v2,val,zero,al,rd0,rd1,rd2,rd3]
    constructor
    · simp [ambient,sp,live] at am ⊢
      exact am
    intro i hi a d
    have g := regs i hi a d
    simpa [State.readReg64,RegFile.read,smallReg (j:=0#5) hi (by decide),smallReg (j:=1#5) hi (by decide),smallReg (j:=2#5) hi (by decide),smallReg (j:=3#5) hi (by decide),smallReg (j:=4#5) hi (by decide),smallReg (j:=5#5) hi (by decide),smallReg (j:=6#5) hi (by decide),smallReg (j:=7#5) hi (by decide),d] using g
  obtain ⟨loc,tr,ready⟩ := check
  have run := loc.run
  rw [tr] at run
  obtain ⟨fix,next,one,m⟩ := ready
  refine ⟨_,run,fix,next,by simpa [status,len,zero] using one,?_⟩
  rw [m,result,if_neg len,reference,if_neg len]
  dsimp only
  change q.offset = 0 at zero
  rw [if_pos zero]
  exact ⟨rfl,widenBefore st,stackFinish e (weaken (allocated e.valid b s).1 (fun _ x => .inl x))⟩


end Libp2p.StreamQueue.ARM64
