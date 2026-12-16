import Proofs.StreamQueueARM64Check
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



def Prepared (b : Word) (s t : State) (q : Request) :=
  Fixed s t ∧ t.pc = b+88 ∧
  t.mem = Memory.write64 (postAlloc b s q) (link (ptr s) q) q.offset ∧
  ptr t = ptr s ∧ src t = src s ∧ t.readReg64 .x3 = q.offset ∧
  t.readReg64 .x4 = slot (ptr s) q ∧ t.readReg64 .x5 = word q.count ∧
  t.readReg64 .x7 = word q.pending

theorem linkStable (v : Valid q) (nz : q.offset ≠ 0) (b : Word) (s : State) :
    Stable (owned s q) s.mem (Memory.write64 (postAlloc b s q) (link (ptr s) q) q.offset) :=
  wordStable (widenBefore (allocStable v b s)) (fun _ x => .inr (.inr ⟨nz,.inl x⟩))

theorem headPath (e : CallBoundary b s q) (nz : q.offset ≠ 0)
    (tail : q.tail = none) (h : Ready b s t q) :
    ∃ u, Segment b t (inspectTrace b s q ++ attachTrace b s q) u ∧ Prepared b s u q := by
  obtain ⟨⟨live,sp,am,regs⟩,pc,mem,p,key,source,off⟩ := h
  have st := allocStable e.valid b s
  have im := loaded e (widenBefore st)
  have im2 := loaded e (linkStable e.valid nz b s)
  have v0 := (keep st e.rowApart).trans e.data.stream
  have v1 := (keep st e.countApart).trans e.data.count
  have v2 := (keep st e.tailApart).trans e.data.tail
  have v3 := (keep st e.totalApart).trans e.data.pending
  have edge : link (ptr s) q = slot (ptr s) q+88 := by
    simp [link,Request.link,tail,slot,word,BitVec.ofNat_add,BitVec.add_assoc]
  rw [tail] at v2
  change _ = 18446744073709551615#64 at v2
  have cmn (x : Word) : (AddWithCarry64 x 1#64 false).2.z = decide (x = 18446744073709551615#64) := GSAlloc.ARM64.nilFlag x
  have rd0 := st.2.1 _ _ e.rowR
  have rd1 := st.2.1 _ _ e.countR
  have rd2 := st.2.1 _ _ e.tailR
  have rd3 := st.2.1 _ _ e.totalR
  have wr0 := (st.2.2.1 _ _).trans (e.linkW nz)
  rw [edge] at im2 wr0
  simp [ptr,arg,src,slot,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,
    RegFile.read,BitVec.add_assoc] at v0 v1 v2 v3 rd0 rd1 rd2 rd3 wr0 im2 p key source off edge
  let xs : List (Fin 38) := [11, 12, 13, 14, 15, 16, 17, 18, 19]
  have check : Located b t xs ∧ trace b t xs = (inspectTrace b s q ++ attachTrace b s q) ∧
      Prepared b s (roll b t xs) q := by
    simp (config := {decide := true}) [xs,trace,Located,roll,scalar,r64,address,accesses,instructions,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.spAligned,RegFile.read,RegFile.write,Reg.lr,Reg.x29,allowed,Fixed,Kept,State.setPState,
      ptr,arg,src,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,extendVal,
      BitVec.sub_eq_add_neg,BitVec.add_assoc,pc,sp,live,im,
      Prepared,inspectTrace,attachTrace,headTrace,tailTrace,tail,slot,mem,p,key,source,off,edge,im2,
      v0,v1,v2,v3,rd0,rd1,rd2,rd3,wr0,cmn,GSAlloc.ARM64.nilFlag,GSAlloc.nilLink,HeapFree.nilLink]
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

theorem tailPath (e : CallBoundary b s q) (nz : q.offset ≠ 0)
    {z : Nat} (tail : q.tail = some z) (h : Ready b s t q) :
    ∃ u, Segment b t (inspectTrace b s q ++ attachTrace b s q) u ∧ Prepared b s u q := by
  obtain ⟨⟨live,sp,am,regs⟩,pc,mem,p,key,source,off⟩ := h
  have st := allocStable e.valid b s
  have im := loaded e (widenBefore st)
  have im2 := loaded e (linkStable e.valid nz b s)
  have v0 := (keep st e.rowApart).trans e.data.stream
  have v1 := (keep st e.countApart).trans e.data.count
  have v2 := (keep st e.tailApart).trans e.data.tail
  have v3 := (keep st e.totalApart).trans e.data.pending
  have edge : link (ptr s) q = ptr s+word z := by
    simp [link,Request.link,tail,slot,word,BitVec.ofNat_add,BitVec.add_assoc]
  rw [tail] at v2
  change _ = word z at v2
  have nonnil : word z ≠ 18446744073709551615#64 := tailNotNil e.valid tail
  have cmn (x : Word) : (AddWithCarry64 x 1#64 false).2.z = decide (x = 18446744073709551615#64) := GSAlloc.ARM64.nilFlag x
  have rd0 := st.2.1 _ _ e.rowR
  have rd1 := st.2.1 _ _ e.countR
  have rd2 := st.2.1 _ _ e.tailR
  have rd3 := st.2.1 _ _ e.totalR
  have wr0 := (st.2.2.1 _ _).trans (e.linkW nz)
  rw [edge] at im2 wr0
  simp [ptr,arg,src,slot,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,
    RegFile.read,BitVec.add_assoc] at v0 v1 v2 v3 rd0 rd1 rd2 rd3 wr0 im2 p key source off edge
  let xs : List (Fin 38) := [11, 12, 13, 14, 15, 16, 17, 20, 21]
  have check : Located b t xs ∧ trace b t xs = (inspectTrace b s q ++ attachTrace b s q) ∧
      Prepared b s (roll b t xs) q := by
    simp (config := {decide := true}) [xs,trace,Located,roll,scalar,r64,address,accesses,instructions,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.spAligned,RegFile.read,RegFile.write,Reg.lr,Reg.x29,allowed,Fixed,Kept,State.setPState,
      ptr,arg,src,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,extendVal,
      BitVec.sub_eq_add_neg,BitVec.add_assoc,pc,sp,live,im,
      Prepared,inspectTrace,attachTrace,headTrace,tailTrace,tail,slot,mem,p,key,source,off,edge,im2,
      v0,v1,v2,v3,rd0,rd1,rd2,rd3,wr0,cmn,GSAlloc.ARM64.nilFlag,GSAlloc.nilLink,HeapFree.nilLink,nonnil]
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


end Libp2p.StreamQueue.ARM64
