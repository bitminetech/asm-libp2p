import Proofs.OnStreamCloseARM64Ready
import Proofs.ChunkTakeARM64Copy

namespace Libp2p.ChunkTake.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}


theorem endCopy (e : CallBoundary b s q) {x y : Word} (h : Held s t q (b+64) x y 0)
    (st : Stable (working s q) s.mem t.mem) :
    ∃ u, Segment b t (book b) u ∧ Held s u q (b+92) x y 0 ∧ u.mem = t.mem := by
  obtain ⟨ip,live,sp,env,regs,pt,ar,ck,ln,sent,amount,src,destPtr,val⟩ := h
  have im := loaded e (widen st workOwned)
  simp [ptr,arg,dst,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,
      word,HeapFree.word,frame,spills,chunk,stream,source,dest,BitVec.sub_eq_add_neg] at ip sp env pt ar ck ln sent amount src destPtr val
  let path : List (Fin 43) := [16]
  have all : Located b t path ∧ trace b t path = book b ∧
      Held s (roll b t path) q (b+92) x y 0 ∧ (roll b t path).mem = t.mem := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,ambient,allowed,
      evalAddrMode,MemWidth.bytes,address,e.start,e.running,e.code,logic,OnStreamClose.ARM64.carry,
      HeapFree.ARM64.equalFlag,HeapFree.ARM64.nilFlag,Kept,ptr,arg,dst,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,
      word,HeapFree.word,frame,spills,chunk,stream,source,dest,BitVec.sub_eq_add_neg,
      book,Held,im,ip,live,sp,env,pt,ar,ck,ln,sent,amount,src,destPtr,val]
    refine ⟨?_,?_⟩
    · simpa [ambient,sp,live,e.running,frame,BitVec.sub_eq_add_neg] using env
    all_goals
      intro i hi h29 h30 h31
      have orig := regs i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,h31] at orig
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,orig,keepSmall hi 0#5 (by decide)]
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

theorem loop (e : CallBoundary b s q) {x y : Word} {n : Nat}
    (h : Held s t q (b+64) x y (word n)) (st : Stable (working s q) s.mem t.mem)
    (fit : n < 2^64)
    (src : ∀ j < n, stateBytes s q (x+word j) ∧ s.mem.canRead (x+word j) 1 = true)
    (dst : ∀ j < n, transport s q (y+word j) ∧ s.mem.canWrite (y+word j) 1 = true) :
    ∃ u z w, Segment b t (payloadTrace (copyStep b) x y n ++ book b) u ∧
      Held s u q (b+92) z w 0 ∧ u.mem = copy s.mem.read8 Memory.write8 x y t.mem n := by
  induction n generalizing t x y with
  | zero =>
    obtain ⟨u,sg,hu,mu⟩ := endCopy e h st
    exact ⟨u,x,y,sg,hu,mu⟩
  | succ n ih =>
    have nz : word (n+1) ≠ 0#64 := by
      intro eq
      have := congrArg BitVec.toNat eq
      simp [word,HeapFree.word,Nat.mod_eq_of_lt fit] at this
    have rs := src 0 (by omega)
    have ws := dst 0 (by omega)
    simp [word,HeapFree.word] at rs ws
    obtain ⟨u,step,next,mem⟩ := one e h st nz rs.1 ws.1 rs.2 ws.2 rfl
    rw [show word (n+1)-1 = word n by
      simp [word,HeapFree.word,BitVec.ofNat_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]] at next
    have st' : Stable (working s q) s.mem u.mem := by rw [mem]; exact byteStable st (.inr ws.1) _
    have add (p : Word) (j : Nat) : p+1+word j = p+word (1+j) := by
      simp [word,HeapFree.word,BitVec.ofNat_add,BitVec.add_assoc]
    obtain ⟨v,z,w,run,held,endMem⟩ := ih next st' (by omega)
      (fun j hj => by rw [add]; exact src _ (by omega))
      (fun j hj => by rw [add]; exact dst _ (by omega))
    rw [payloadTrace,List.append_assoc]
    exact ⟨v,z,w,step.append run,held,by rw [endMem,mem,copy]⟩

end Libp2p.ChunkTake.ARM64
