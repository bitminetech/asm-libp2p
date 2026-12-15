import Proofs.PeerTopicARM64Memory
import Proofs.OnStreamCloseARM64Ready
namespace Libp2p.PeerTopic.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 65000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}


def Inv (b : Word) (s : State) (q : Request) (i : Nat) (t : State) :=
  t.pc = b+104 ∧ t.status = .Running ∧ ambient t = ambient s ∧
  t.readReg64 .x1 = arg s+32 ∧ t.readReg64 .x2 = word i ∧ t.readReg64 .x3 = word q.n ∧
  t.readReg64 .x5 = dest (ptr s) q+40 ∧ t.readReg64 .lr = s.readReg64 .lr ∧
  ∀ j : BitVec 5, 16 ≤ j.toNat → t.readReg64 (.gpr j) = s.readReg64 (.gpr j)

def pre (b : Word) (s : State) (q : Request) : List Observation :=
  [(b,[.read ((arg s)+16) 8]), (b+4,[]), (b+8,[]), (b+12,[.read ((ptr s)+8) 8]), (b+16,[.read ((ptr s)+16) 8]), (b+20,[]), (b+24,[.read ((ptr s)) 8]), (b+28,[]), (b+32,[]), (b+36,[]), (b+40,[]), (b+44,[.read ((input s)) 8]), (b+48,[.read ((input s)+8) 8]), (b+52,[]), (b+56,[.write ((ptr s)+16) 8]), (b+60,[.write ((dest (ptr s) q)) 8]), (b+64,[]), (b+68,[.write ((dest (ptr s) q)+8) 8]), (b+72,[.write ((dest (ptr s) q)+16) 8]), (b+76,[.write ((dest (ptr s) q)+24) 8]), (b+80,[]), (b+84,[.write (tail (ptr s) q) 8]), (b+88,[.write ((dest (ptr s) q)+32) 8]), (b+92,[]), (b+96,[]), (b+100,[])]

def roundEvents (b : Word) (s : State) (q : Request) (i : Nat) : List Observation :=
  [(b+104,[]), (b+108,[]), (b+112,[.read ((arg s)+32+word i) 1]), (b+116,[.write (dest (ptr s) q+40+word i) 1]), (b+120,[]), (b+124,[])]

def doneEvents (b : Word) (_s : State) : List Observation :=
  [(b+104,[]), (b+108,[]), (b+128,[]), (b+132,[])]

theorem one (e : CallBoundary b s q) (hf : fits q) {j : Nat} (hj : j < q.n)
    (inv : Inv b s q j t) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment b t (roundEvents b s q j) u ∧ Inv b s q (j+1) u ∧
      u.mem = Memory.write8 t.mem (dest (ptr s) q+40+word j) (q.payload j) := by
  have im := loaded e st
  have im1 := loaded e (payloadStable hf st hj)
  have src := sourceByte e st hj
  have grantR := (st.2.1 _ _ (e.source j hj))
  have grantW := (st.2.2.1 _ _).trans (e.destByte hf j hj)
  have neq : word j ≠ word q.n := by
    have bound := e.valid.name
    intro eq
    have a := congrArg BitVec.toNat eq
    simp [word, Nat.mod_eq_of_lt (show j < 2^64 by omega),Nat.mod_eq_of_lt (show q.n < 2^64 by omega)] at a
    omega
  have inc : word j + 1 = word (j+1) := (BitVec.ofNat_add j 1).symm
  obtain ⟨pc,live,kept,srcPtr,idx,len,dstPtr,lr,regs⟩ := inv
  let xs : List (Fin 36) := [26, 27, 28, 29, 30, 31]
  have check : Located b t xs ∧ trace b t xs = roundEvents b s q j ∧
      Inv b s q (j+1) (roll b t xs) ∧ (roll b t xs).mem =
        Memory.write8 t.mem (dest (ptr s) q+40+word j) (q.payload j) := by
    simp [ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read] at im1 src grantR grantW srcPtr idx len dstPtr lr
    simp [ambient,live] at kept
    have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    simp [Inv,xs,roundEvents,trace,Located,roll,scalar,r64,address,accesses,instructions,extendVal,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.setPState,RegFile.read,RegFile.write,Reg.lr,ambient,allowed,
      ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,pc,live,kept,srcPtr,idx,len,dstPtr,im,im1,src,grantR,grantW,neq,inc,lr]
    constructor
    · exact inc
    all_goals intro i hi; simpa [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide)] using regs i hi
  obtain ⟨loc,tr,ready,mem⟩ := check
  exact ⟨_,tr ▸ loc.run,ready,mem⟩

end Libp2p.PeerTopic.ARM64
