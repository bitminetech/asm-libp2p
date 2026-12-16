import Proofs.StreamQueueARM64Prepare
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



def Held (s t : State) (pc a d v : Word) :=
  Fixed s t ∧ t.pc = pc ∧ src t = a ∧ t.readReg64 .x3 = d ∧ t.readReg64 .x5 = v

def marked (b : Word) (s : State) (q : Request) :=
  Memory.write64 (postAlloc b s q) (link (ptr s) q) q.offset
def attached (b : Word) (s : State) (q : Request) :=
  Memory.write64 (marked b s q) (slot (ptr s) q+96) q.offset

theorem attachedStable (v : Valid q) (nz : q.offset ≠ 0) (b : Word) (s : State) :
    Stable (owned s q) s.mem (attached b s q) :=
  wordStable (linkStable v nz b s) (fun _ x => .inr (.inr ⟨nz,.inr (.inl x)⟩))
theorem linkedStable (v : Valid q) (nz : q.offset ≠ 0) (b : Word) (s : State) :
    Stable (owned s q) s.mem (linked b s q) :=
  wordStable (attachedStable v nz b s) (fun _ x => .inr (.inr ⟨nz,.inr (.inr (.inl x))⟩))

theorem commit (e : CallBoundary b s q) (nz : q.offset ≠ 0) (h : Prepared b s t q) :
    ∃ u, Segment b t (commitTrace b s q) u ∧
      Held s u (b+108) (src s) (dst (ptr s) q) (word q.count) ∧ u.mem = linked b s q := by
  obtain ⟨⟨live,sp,am,regs⟩,pc,mem,p,source,off,row,len,total⟩ := h
  have st := linkStable e.valid nz b s
  have im := loaded e st
  have im2 := loaded e (attachedStable e.valid nz b s)
  have im3 := loaded e (linkedStable e.valid nz b s)
  have sum : word q.pending + word q.count = word (q.pending+q.count) := (BitVec.ofNat_add ..).symm
  have w0 := (st.2.2.1 _ _).trans (e.tailW nz)
  have w1 := ((attachedStable e.valid nz b s).2.2.1 _ _).trans (e.totalW nz)
  simp [ptr,src,HeapFree.ARM64.ptr,slot,State.readReg64,RegFile.read,linked,attached,marked,enqueue,link,
    BitVec.add_assoc] at p source off row len total mem im im2 im3 w0 w1
  let xs : List (Fin 38) := [22, 23, 24, 25, 26]
  have check : Located b t xs ∧ trace b t xs = commitTrace b s q ∧
      Held s (roll b t xs) (b+108) (src s) (dst (ptr s) q) (word q.count) ∧ (roll b t xs).mem = linked b s q := by
    simp (config := {decide := true}) [xs,trace,Located,roll,scalar,r64,address,accesses,instructions,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.spAligned,RegFile.read,RegFile.write,Reg.lr,Reg.x29,allowed,Fixed,Kept,State.setPState,
      ptr,arg,src,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,extendVal,
      BitVec.sub_eq_add_neg,BitVec.add_assoc,pc,sp,live,im,
      Held,commitTrace,linked,enqueue,link,dst,slot,p,source,off,row,len,total,mem,sum,im2,im3,w0,w1]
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
