import Proofs.OnTopicParamsARM64Memory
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


def Frame (pc : Word) (s t : State) (v : Word) :=
  t.pc = pc ∧ t.status = .Running ∧ ambient t = ambient s ∧
  t.readReg64 .x1 = arg s ∧ t.readReg64 .x2 = input s ∧
  t.readReg64 .x7 = v ∧ t.readReg64 .lr = s.readReg64 .lr ∧
  ∀ j : BitVec 5, 16 ≤ j.toNat → t.readReg64 (.gpr j) = s.readReg64 (.gpr j)

def Cursor (pc : Word) (s : State) (q : Request) (i : Nat) (t : State) :=
  Frame pc s t (word i) ∧ t.readReg64 .x3 = record (ptr s) q i ∧
  t.readReg64 .x4 = word q.entries.length ∧ t.mem = s.mem

def Copy (pc : Word) (s : State) (q : Request) (i j : Nat) (t : State) :=
  Frame pc s t (word i) ∧ t.readReg64 .x3 = record (ptr s) q i+16 ∧
  t.readReg64 .x8 = displacement j

theorem one (e : CallBoundary b s q) {i j : Nat}
    (hi : i < q.entries.length) (hj : j < 55)
    (inv : Copy (b+84) s q i j t) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment b t (copyTrace b (arg s) (record (ptr s) q i) j) u ∧ Copy (if j+1 = 55 then b+104 else b+84) s q i (j+1) u ∧
      u.mem = Memory.write64 t.mem (record (ptr s) q i+16+displacement j) (keyWord q j) := by
  have inv0 := inv
  have im := loaded e st
  have im1 := loaded e (payloadStable hi hj st)
  have src := sourceWord e st hj
  have grantR := (st.2.1 _ _ (e.source j hj))
  have grantW := (st.2.2.1 _ _).trans (e.writes _ ((available hi).2.2 j hj))
  have inc := displacement_next j
  have last := copy_end (i := j+1) (by omega)
  obtain ⟨⟨pc,live,kept,srcPtr,outPtr,idx,lr,regs⟩,dstPtr,off⟩ := inv
  let xs : List (Fin 35) := [21, 22, 23, 24, 25]
  have check : Located b t xs ∧ trace b t xs = copyTrace b (arg s) (record (ptr s) q i) j ∧
      Copy (if j+1 = 55 then b+104 else b+84) s q i (j+1) (roll b t xs) ∧
      (roll b t xs).mem = Memory.write64 t.mem (record (ptr s) q i+16+displacement j) (keyWord q j) := by
    by_cases endtest : j = 54
    all_goals simp [endtest,ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read] at srcPtr outPtr idx lr dstPtr off im im1 src grantR grantW inc last
    all_goals simp [ambient,live] at kept
    all_goals have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    all_goals simp (config := {decide := true}) [Frame,Cursor,Copy,xs,trace,Located,roll,scalar,r64,address,accesses,instructions,extendVal,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.setPState,RegFile.read,RegFile.write,Reg.lr,ambient,allowed,
      ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,pc,live,kept,srcPtr,outPtr,idx,lr,dstPtr,off,im,im1,src,grantR,grantW,inc,last,copyTrace,endtest]
    all_goals try intro i hi; simpa [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide)] using regs i hi
    all_goals try split <;> simp_all only [↓reduceIte,not_true_eq_false,false_or,true_and,not_false_eq_true]
  obtain ⟨loc,tr,ready⟩ := check
  exact ⟨_,tr ▸ loc.run,ready⟩

end Libp2p.OnTopicParams.ARM64
