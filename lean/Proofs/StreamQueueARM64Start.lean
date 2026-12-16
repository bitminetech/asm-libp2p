import Proofs.StreamQueueARM64Memory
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


def Kept (s t : State) : Prop :=
  ∀ i : BitVec 5, 16 ≤ i.toNat → i ≠ 29 → i ≠ 30 →
    t.readReg64 (.gpr i) = s.readReg64 (.gpr i)
def Fixed (s t : State) := t.status = .Running ∧ t.sp = frame s ∧
  ambient t = ambient {s with sp := frame s} ∧ Kept s t
def ToAlloc (b : Word) (s t : State) := Fixed s t ∧ t.pc = b-272 ∧
  ptr t = ptr s ∧ arg t = arg s ∧ t.readReg64 .lr = b+28 ∧ t.mem = spill s (saved s)
def Resume (b : Word) (s t : State) (q : Request) :=
  Fixed s t ∧ t.pc = b+144 ∧ ptr t = status q ∧ t.mem = result b s q ∧
  Stable (owned s q) s.mem t.mem ∧
  t.mem.read64 (frame s) = s.readReg64 .x29 ∧ t.mem.read64 (frame s+8) = s.readReg64 .lr

theorem readApart (m : Memory) (a : Word) (i j : Nat) (diff : i+8 ≤ j) (bound : j ≤ 64)
    (v : Word) :
    (m.write64 (a+word j) v).read64 (a+word i) = m.read64 (a+word i) := by
  apply keep (wordStable (self (Bytes (a+word j) 8) m) (fun _ x => x))
  rintro k hk ⟨l,hl,eq⟩
  simp only [word,BitVec.add_assoc] at eq
  have same := congrArg BitVec.toNat eq
  simp [BitVec.toNat_add] at same
  omega

theorem restore (s : State) :
    (saved s).read64 (frame s) = s.readReg64 .x29 ∧
    (saved s).read64 (frame s+8) = s.readReg64 .lr := by
  have g := readApart (s.mem.write64 (frame s) (s.readReg64 .x29)) (frame s) 0 8
    (by decide) (by decide) (s.readReg64 .lr)
  exact ⟨by simpa [word,saved,readWordWrite] using g,readWordWrite _ _ _⟩

theorem smallReg {i j : BitVec 5} (hi : 16 ≤ i.toNat) (hj : j.toNat < 16) : i ≠ j :=
  fun h => by rw [h] at hi; omega

theorem first (e : CallBoundary b s q) (h : q.count ≠ 0) :
    ∃ t, Segment b s (firstTrace b s) t ∧ ToAlloc b s t := by
  let xs : List (Fin 38) := [0, 1, 2, 3, 4, 5, 6]
  have nz := nonzero e.valid h
  have st := savedStable s
  have im := loaded e (widenLocal st)
  have im2 := loaded e (widenLocal (spillStable s))
  have al := spAlignedOf s e.stackAlignment
  have al2 := spAlignedOf ({s with sp := frame s} : State) (frameAligned e)
  have w0 := (e.stack 0 (by decide)).2
  have w1 := (e.stack 1 (by decide)).2
  have w2 := (st.2.2.1 _ _).trans (e.stack 2 (by decide)).2
  have w3 := (st.2.2.1 _ _).trans (e.stack 3 (by decide)).2
  have rd := st.2.1 _ _ e.countR
  have val := (keep st (a:=arg s+8) (fun j hj x => e.countApart j hj (.inl x))).trans e.data.count
  have w4 := ((pairStable s).2.2.1 _ _).trans (e.stack 4 (by decide)).2
  have im1 := loaded e (widenLocal (pairStable s))
  simp [arg,HeapFree.ARM64.arg,src,pair,ptr,HeapFree.ARM64.ptr,saved,spill,frame,State.spAligned,State.readReg64,Reg.x29,Reg.lr,
    RegFile.read,word,BitVec.sub_eq_add_neg,BitVec.add_assoc] at w4 im1 im im2 al al2 w0 w1 w2 w3 rd val
  change BitVec.ofNat 64 q.count ≠ 0#64 at nz
  have check : Located b s xs ∧ trace b s xs = firstTrace b s ∧
      ToAlloc b s (roll b s xs) := by
    simp (config := {decide := true}) [xs,trace,Located,roll,scalar,r64,address,accesses,instructions,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.spAligned,RegFile.read,RegFile.write,Reg.lr,Reg.x29,ambient,allowed,Fixed,Kept,
      ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,
      BitVec.sub_eq_add_neg,BitVec.add_assoc,ToAlloc,startTrace,firstTrace,saveTrace,okTrace,pair,src,frame,saved,spill,
      e.code,e.start,e.running,im,im1,w4,im2,al,al2,w0,w1,w2,w3,rd,val,nz]
    intro i hi h29 h30
    simp [show i ≠ 0#5 from smallReg hi (by decide),show i ≠ 3#5 from smallReg hi (by decide), h29,h30]
  obtain ⟨loc,tr,ready⟩ := check
  have run := loc.run
  rw [tr] at run
  exact ⟨_,run,ready⟩

theorem empty (e : CallBoundary b s q) (h : q.count = 0) :
    ∃ t, Segment b s (emptyTrace b s) t ∧ Resume b s t q := by
  let xs : List (Fin 38) := [0, 1, 2, 3, 33, 34]
  have st := savedStable s
  have im := loaded e (widenLocal st)
  have im2 := loaded e (widenLocal (spillStable s))
  have al := spAlignedOf s e.stackAlignment
  have al2 := spAlignedOf ({s with sp := frame s} : State) (frameAligned e)
  have w0 := (e.stack 0 (by decide)).2
  have w1 := (e.stack 1 (by decide)).2
  have w2 := (st.2.2.1 _ _).trans (e.stack 2 (by decide)).2
  have w3 := (st.2.2.1 _ _).trans (e.stack 3 (by decide)).2
  have rd := st.2.1 _ _ e.countR
  have val := (keep st (a:=arg s+8) (fun j hj x => e.countApart j hj (.inl x))).trans e.data.count
  have w4 := ((pairStable s).2.2.1 _ _).trans (e.stack 4 (by decide)).2
  have im1 := loaded e (widenLocal (pairStable s))
  simp [arg,HeapFree.ARM64.arg,src,pair,ptr,HeapFree.ARM64.ptr,saved,spill,frame,State.spAligned,State.readReg64,Reg.x29,Reg.lr,
    RegFile.read,word,BitVec.sub_eq_add_neg,BitVec.add_assoc] at w4 im1 im im2 al al2 w0 w1 w2 w3 rd val
  simp [h,word] at val
  have check : Located b s xs ∧ trace b s xs = emptyTrace b s ∧
      Fixed s (roll b s xs) ∧ (roll b s xs).pc = b+144 ∧ ptr (roll b s xs) = 0 ∧ (roll b s xs).mem = saved s := by
    simp (config := {decide := true}) [xs,trace,Located,roll,scalar,r64,address,accesses,instructions,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.spAligned,RegFile.read,RegFile.write,Reg.lr,Reg.x29,ambient,allowed,Fixed,Kept,
      ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,
      BitVec.sub_eq_add_neg,BitVec.add_assoc,ToAlloc,startTrace,emptyTrace,saveTrace,okTrace,pair,src,frame,saved,spill,
      e.code,e.start,e.running,im,im1,w4,im2,al,al2,w0,w1,w2,w3,rd,val]
    intro i hi h29 h30
    simp [show i ≠ 0#5 from smallReg hi (by decide),show i ≠ 3#5 from smallReg hi (by decide), h29,h30]
  obtain ⟨loc,tr,ready⟩ := check
  have run := loc.run
  rw [tr] at run
  obtain ⟨fix,pc,zero,mem⟩ := ready
  refine ⟨_,run,fix,pc,by simpa [status,h] using zero,?_⟩
  rw [mem,result,if_pos h]
  exact ⟨rfl,widenLocal st,restore s⟩

end Libp2p.StreamQueue.ARM64
