import Proofs.OnTopicParamsScanARM64Call
import Proofs.OnTopicParamsARM64Walk
import Proofs.OnStreamCloseARM64Ready
namespace Libp2p.OnTopicParams.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 65000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}


def Handoff (b : Word) (s : State) (q : Request) (t : State) :=
  Frame b s t (search q) ∧ t.mem = s.mem ∧
  (search q = sentinel → t.readReg64 .x3 = record (ptr s) q q.entries.length ∧
    t.readReg64 .x4 = word q.entries.length) ∧
  (search q ≠ sentinel → (search q).toNat < q.entries.length ∧
    t.readReg64 .x3 = record (ptr s) q (search q).toNat)

theorem handoff (e : CallBoundary b s q) :
    ∃ t, TopicGet.Scan.ARM64.ObservedRun (b-120) s (searchEvents b s q) t ∧ Handoff b s q t := by
  obtain ⟨loc,found,tr⟩ := OnTopicParamsSearch.ARM64.search_execution e.scan
  have run := loc.observed
  rw [tr] at run
  obtain ⟨amb,preserve⟩ := TopicGet.Scan.ARM64.abi_roll s (OnTopicParamsSearch.ARM64.callSites q.toRequest)
  refine ⟨_,run,⟨?_,found.live,amb,found.src,found.out,found.valueAt,found.link,?_⟩,
    found.mem,found.absent,found.present⟩
  · rw [found.pc]
    bv_omega
  · intro j hj
    apply preserve
    simp
    bv_omega

theorem nilFlag (x : Word) : (AddWithCarry64 x 1#64 false).2.z = decide (x = sentinel) := by
  simp [AddWithCarry64,sentinel,TopicFind.sentinel]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,decide_eq_true_eq,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le x (by decide : 64 ≤ 65),BitVec.setWidth_eq]
  bv_omega

theorem hit (e : CallBoundary b s q) (start : Handoff b s q t)
    (test : search q ≠ sentinel) :
    ∃ u, Segment b t (testTrace b) u ∧ Frame (b+116) s u (search q) ∧ u.mem = s.mem ∧
      (search q).toNat < q.entries.length ∧ u.readReg64 .x3 = record (ptr s) q (search q).toNat := by
  obtain ⟨⟨pc,live,kept,srcPtr,outPtr,idx,lr,regs⟩,mem,_,present⟩ := start
  obtain ⟨hi,addr⟩ := present test
  have im := loaded e (initial s q)
  let xs : List (Fin 35) := [0, 1]
  have check : Located b t xs ∧ trace b t xs = testTrace b ∧
      Frame (b+116) s (roll b t xs) (search q) ∧ (roll b t xs).mem = s.mem ∧
      (search q).toNat < q.entries.length ∧ (roll b t xs).readReg64 .x3 = record (ptr s) q (search q).toNat := by
    simp [ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read] at srcPtr outPtr idx lr mem im test addr
    simp [ambient,live] at kept
    have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    simp (config := {decide := true}) [Frame,Cursor,Copy,xs,trace,Located,roll,scalar,r64,address,accesses,instructions,extendVal,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.setPState,RegFile.read,RegFile.write,Reg.lr,ambient,allowed,
      ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,pc,live,kept,srcPtr,outPtr,idx,lr,mem,im,test,addr,hi,testTrace,missTrace,nilFlag]
    all_goals try intro i hi; simpa [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide)] using regs i hi
  obtain ⟨loc,tr,ready⟩ := check
  exact ⟨_,tr ▸ loc.run,ready⟩

theorem restart (e : CallBoundary b s q) (start : Handoff b s q t)
    (test : search q = sentinel) :
    ∃ u, Segment b t (testTrace b ++ missTrace b) u ∧ Cursor (b+24) s q 0 u := by
  obtain ⟨⟨pc,live,kept,srcPtr,outPtr,idx,lr,regs⟩,mem,absent,_⟩ := start
  have im := loaded e (initial s q)
  obtain ⟨ptrAt,total⟩ := absent test
  have zero : word 0 = 0#64 := rfl
  have reset := rewind (ptr s) q
  let xs : List (Fin 35) := [0, 1, 2, 3, 4, 5]
  have check : Located b t xs ∧ trace b t xs = testTrace b ++ missTrace b ∧
      Cursor (b+24) s q 0 (roll b t xs) := by
    simp [ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read] at srcPtr outPtr idx lr mem im test ptrAt total zero reset
    simp [ambient,live] at kept
    have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    simp (config := {decide := true}) [Frame,Cursor,Copy,xs,trace,Located,roll,scalar,r64,address,accesses,instructions,extendVal,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.setPState,RegFile.read,RegFile.write,Reg.lr,ambient,allowed,
      ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,pc,live,kept,srcPtr,outPtr,idx,lr,mem,im,test,ptrAt,total,zero,reset,testTrace,missTrace,nilFlag]
    all_goals try intro i hi; simpa [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide)] using regs i hi
  obtain ⟨loc,tr,ready⟩ := check
  exact ⟨_,tr ▸ loc.run,ready⟩


end Libp2p.OnTopicParams.ARM64
