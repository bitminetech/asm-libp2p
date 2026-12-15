import Proofs.OnTopicParamsARM64Setup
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


theorem setFlag (e : CallBoundary b s q) {i : Nat} (hi : i < q.entries.length)
    (fr : Frame (b+116) s t (word i)) (mem : t.mem = s.mem)
    (dest : t.readReg64 .x3 = record (ptr s) q i) :
    ∃ u, Segment b t (updateTrace b (record (ptr s) q i)) u ∧
      Copy (b+84) s q i 38 u ∧ u.mem = Memory.write64 s.mem (record (ptr s) q i+8) (q.flags i ||| 2) := by
  obtain ⟨pc,live,kept,srcPtr,outPtr,idx,lr,regs⟩ := fr
  have h1 := (available (s := s) hi).2.1
  have grant0 := e.readFlags i hi
  have grant1 := e.writes _ h1
  have flag := e.flags i hi
  have im := loaded e (initial s q)
  have im1 := loaded e (storeStable (initial s q) h1 (q.flags i ||| 2))
  have off : displacement 38 = 304#64 := rfl
  let xs : List (Fin 35) := [29,30,31,32,33,34]
  have check : Located b t xs ∧ trace b t xs = updateTrace b (record (ptr s) q i) ∧
      Copy (b+84) s q i 38 (roll b t xs) ∧ (roll b t xs).mem = Memory.write64 s.mem (record (ptr s) q i+8) (q.flags i ||| 2) := by
    simp [header,ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read] at srcPtr outPtr idx lr dest mem grant0 grant1 im im1 flag off
    simp [ambient,live] at kept
    have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    simp (config := {decide := true}) [Frame,Cursor,Copy,xs,trace,Located,roll,scalar,r64,address,accesses,instructions,extendVal,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.setPState,RegFile.read,RegFile.write,Reg.lr,ambient,allowed,
      ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,pc,live,kept,srcPtr,outPtr,idx,lr,dest,mem,grant0,grant1,im,im1,flag,off,updateTrace]
    all_goals try intro i hi; simpa [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide)] using regs i hi
  obtain ⟨loc,tr,ready⟩ := check
  exact ⟨_,tr ▸ loc.run,ready⟩

end Libp2p.OnTopicParams.ARM64
