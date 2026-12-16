import Proofs.StreamQueueARM64Loop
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



theorem success (e : CallBoundary b s q) {a d : Word} (len : q.count ≠ 0) (nz : q.offset ≠ 0)
    (h : Held s t (b+132) a d 0)
    (m : t.mem = emit Memory.write8 (dst (ptr s) q) (linked b s q) q.bytes)
    (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment b t (okTrace b) u ∧ Resume b s u q := by
  obtain ⟨⟨live,sp,am,regs⟩,pc,_⟩ := h
  have im := loaded e st
  let xs : List (Fin 38) := [33, 34]
  have check : Located b t xs ∧ trace b t xs = okTrace b ∧
      Fixed s (roll b t xs) ∧ (roll b t xs).pc = b+144 ∧ ptr (roll b t xs) = 0 := by
    simp (config := {decide := true}) [xs,trace,Located,roll,scalar,r64,address,accesses,instructions,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.spAligned,RegFile.read,RegFile.write,Reg.lr,Reg.x29,allowed,Fixed,Kept,State.setPState,
      ptr,arg,src,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,extendVal,
      BitVec.sub_eq_add_neg,BitVec.add_assoc,pc,sp,live,im,
      okTrace]
    constructor
    · simp [ambient,sp,live] at am ⊢
      exact am
    intro i hi a d
    have g := regs i hi a d
    simpa [State.readReg64,RegFile.read,smallReg (j:=0#5) hi (by decide),smallReg (j:=1#5) hi (by decide),smallReg (j:=2#5) hi (by decide),smallReg (j:=3#5) hi (by decide),smallReg (j:=4#5) hi (by decide),smallReg (j:=5#5) hi (by decide),smallReg (j:=6#5) hi (by decide),smallReg (j:=7#5) hi (by decide),d] using g
  obtain ⟨loc,tr,ready⟩ := check
  have run := loc.run
  rw [tr] at run
  obtain ⟨fix,next,val⟩ := ready
  have stat : status q = 0 := by rw [status,if_neg len,if_neg nz]
  have same : t.mem = result b s q := by
    rw [result,if_neg len,reference,if_neg len]
    dsimp only
    rw [if_neg nz]; exact m
  refine ⟨_,run,fix,next,val.trans stat.symm,same,st,?_⟩
  have v := stackFinish e (copyPreserves e.valid nz b s)
  rw [←m] at v
  exact v

theorem middle (e : CallBoundary b s q) (len : q.count ≠ 0) (h : AfterAlloc b s t q) :
    ∃ u, Segment b t (middleTrace b s q) u ∧ Resume b s u q := by
  unfold middleTrace
  by_cases zero : q.offset = 0
  · rw [if_pos zero]; exact failed e len zero h
  rw [if_neg zero]
  obtain ⟨v,start,hv⟩ := ready e zero h
  have paths : ∃ w, Segment b v (inspectTrace b s q ++ attachTrace b s q) w ∧ Prepared b s w q := by
    cases tail : q.tail with
    | none => exact headPath e zero tail hv
    | some z => exact tailPath e zero tail hv
  obtain ⟨w,step,hw⟩ := paths
  obtain ⟨y,last,hy,mem⟩ := commit e zero hw
  have fit := e.valid.heap.request
  rw [e.valid.count] at fit
  have ht : Held s y (copyPC b q.count) (src s) (dst (ptr s) q) (word q.count) := by
    rw [copyPC,if_neg len]; exact hy
  obtain ⟨z,body,hz,m,st⟩ := copyAll e q.bytes (src s) (dst (ptr s) q) fit ht
    (by rw [mem]; exact linkedStable e.valid zero b s)
    (fun i hi => ⟨e.borrowed i hi,e.byteR i hi⟩) e.bytes
    (fun i hi => ⟨.inr (.inr ⟨zero,.inr (.inr (.inr ⟨i,hi,rfl⟩))⟩),e.byteW zero i hi⟩)
  rw [mem] at m
  obtain ⟨u,done,out⟩ := success e len zero hz m st
  exact ⟨u,start.append (((step.append last).append body).append done),out⟩

end Libp2p.StreamQueue.ARM64
