import Proofs.OnTopicParamsARM64One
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


theorem copyAll (e : CallBoundary b s q) {i j n : Nat}
    (hi : i < q.entries.length) (length : j + n = 55)
    (inv : Copy (if j = 55 then b+104 else b+84) s q i j t)
    (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment b t (copies b (arg s) (record (ptr s) q i) j n) u ∧
      Frame (b+104) s u (word i) ∧
      u.mem = fill q Memory.write64 (record (ptr s) q i+16) j t.mem n ∧
      Stable (owned s q) s.mem u.mem := by
  induction n generalizing t j with
  | zero =>
    have last : j = 55 := by omega
    rw [if_pos last] at inv
    exact ⟨t,.stop t,inv.1,rfl,st⟩
  | succ n ih =>
    have hj : j < 55 := by omega
    rw [if_neg (by omega)] at inv
    obtain ⟨u,step,next,mem⟩ := one e hi hj inv st
    have st' : Stable (owned s q) s.mem u.mem := by
      rw [mem]
      exact payloadStable hi hj st
    obtain ⟨v,steps,post,final,stable⟩ := ih (by omega) next st'
    rw [copies,fill,← mem]
    exact ⟨v,step.append steps,post,final,stable⟩

theorem mark (e : CallBoundary b s q) {i : Nat} (hi : i < q.entries.length)
    (cur : Cursor (b+60) s q i t) :
    ∃ u, Segment b t (markTrace b (record (ptr s) q i)) u ∧ Copy (b+84) s q i 0 u ∧ u.mem = header Memory.write64 (record (ptr s) q i) s.mem := by
  obtain ⟨⟨pc,live,kept,srcPtr,outPtr,idx,lr,regs⟩,dest,_,mem⟩ := cur
  obtain ⟨h0,h1,_⟩ := available (s := s) hi
  have grant0 := e.writes _ h0
  have grant1 := e.writes _ h1
  have st1 := storeStable (initial s q) h0 1
  have im := loaded e (initial s q)
  have im1 := loaded e st1
  have im2 := loaded e (markedStable (s := s) hi)
  have zero : displacement 0 = 0#64 := rfl
  have grant2 := (st1.2.2.1 _ _).trans grant1
  let xs : List (Fin 35) := [15, 16, 17, 18, 19, 20]
  have check : Located b t xs ∧ trace b t xs = markTrace b (record (ptr s) q i) ∧
      Copy (b+84) s q i 0 (roll b t xs) ∧ (roll b t xs).mem = header Memory.write64 (record (ptr s) q i) s.mem := by
    simp [header,ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read] at srcPtr outPtr idx lr dest mem grant0 grant1 im im1 im2 zero grant2
    simp [ambient,live] at kept
    have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    simp (config := {decide := true}) [Frame,Cursor,Copy,xs,trace,Located,roll,scalar,r64,address,accesses,instructions,extendVal,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.setPState,RegFile.read,RegFile.write,Reg.lr,ambient,allowed,
      ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,pc,live,kept,srcPtr,outPtr,idx,lr,dest,mem,grant0,grant1,im,im1,im2,zero,grant2,markTrace,header]
    all_goals try intro i hi; simpa [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide)] using regs i hi
  obtain ⟨loc,tr,ready⟩ := check
  exact ⟨_,tr ▸ loc.run,ready⟩

theorem finish (e : CallBoundary b s q) {value : Word} (fr : Frame (b+104) s t value)
    (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment b t (finishTrace b (input s)) u ∧ Preserved s u ∧ ptr u = status q ∧ u.mem = Memory.write64 t.mem (input s) value ∧ Footprint s u q := by
  obtain ⟨pc,live,kept,srcPtr,outPtr,idx,lr,regs⟩ := fr
  have stable := outStable st value
  have im := loaded e st
  have im1 := loaded e stable
  have grant := (st.2.2.1 _ _).trans e.scan.write
  have foot := And.intro stable.1 stable.2.2.2
  let xs : List (Fin 35) := [26, 27, 28]
  have check : Located b t xs ∧ trace b t xs = finishTrace b (input s) ∧
      Preserved s (roll b t xs) ∧ ptr (roll b t xs) = status q ∧ (roll b t xs).mem = Memory.write64 t.mem (input s) value ∧ Footprint s (roll b t xs) q := by
    simp [ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read] at srcPtr outPtr idx lr im im1 foot grant
    simp [ambient,live] at kept
    have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    simp (config := {decide := true}) [Frame,Cursor,Copy,xs,trace,Located,roll,scalar,r64,address,accesses,instructions,extendVal,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.setPState,RegFile.read,RegFile.write,Reg.lr,ambient,allowed,
      ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,pc,live,kept,srcPtr,outPtr,idx,lr,im,im1,foot,grant,finishTrace,Preserved,status,Footprint]
    refine ⟨?_,stable.2.2.2⟩
    all_goals try intro i hi; simpa [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide)] using regs i hi
  obtain ⟨loc,tr,ready⟩ := check
  exact ⟨_,tr ▸ loc.run,ready⟩


end Libp2p.OnTopicParams.ARM64
