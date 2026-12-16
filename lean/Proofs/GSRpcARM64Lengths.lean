import Proofs.GSRpcARM64Init
namespace Libp2p.GSRpc.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open SeenFind (AtByte)

theorem innerTick (e : CallBoundary b s q) {x acc : Word} {mem0 : Memory}
    (h : Counting s t (b+24) x acc mem0) (st : Stable (owned s q) s.mem mem0) :
    ∃ u, Segment b t (innerRound b) u ∧
      Counting s u (if x >>> 7 = 0 then b+36 else b+24) (x >>> 7) (acc+1) mem0 := by
  obtain ⟨ip,live,stk,env,regs,pt,ar,z,d,mem⟩ := h
  have im := loaded e st
  simp [word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6] at ip live stk env pt ar z d mem im
  have other := env
  simp only [ambient,stk,live] at other
  let path : List (Fin 52) := [6, 7, 8]
  have all : Located b t path ∧ trace b t path = innerRound b ∧
      Counting s (roll b t path) (if x >>> 7 = 0 then b+36 else b+24) (x >>> 7) (acc+1) mem0 := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,GSAlloc.ARM64.carryFlag,
      word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,
      innerRound,Counting,ip,live,stk,env,pt,ar,z,d,mem,im,ambient,other,Kept,beq_iff_eq]
    all_goals try split <;> simp_all [ambient]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 2#5 (by decide),keepSmall hi 3#5 (by decide)]
      simpa [State.readReg64,RegFile.read,h31] using regs i hi h29 h30 h31
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

theorem innerLoop (e : CallBoundary b s q) {x acc : Word} {mem0 : Memory} {xs : List Byte}
    (enc : Encoding x xs) (h : Counting s t (b+24) x acc mem0) (st : Stable (owned s q) s.mem mem0) :
    ∃ u, Segment b t (steps (innerRound b) (innerRound b) xs.length) u ∧
      Counting s u (b+36) 0 (acc+word xs.length) mem0 := by
  induction enc generalizing t acc with
  | last w small =>
    obtain ⟨u,sg,d⟩ := innerTick e h st
    rw [if_pos ((zeroShift w).mpr small),(zeroShift w).mpr small] at d
    exact ⟨u,sg,d⟩
  | more w large enc ih =>
    obtain ⟨u,sg,d⟩ := innerTick e h st
    rw [if_neg (mt (zeroShift w).mp large)] at d
    obtain ⟨v,path,hv⟩ := ih d
    refine ⟨v,?_,?_⟩
    · have ne := enc.ne
      rename_i tail
      cases tail with
      | nil => contradiction
      | cons => exact sg.append path
    · rename_i tail
      rw [List.length_cons,Nat.add_comm tail.length,show word (1 + tail.length) =
        1 + word tail.length from BitVec.ofNat_add ..,← BitVec.add_assoc]
      exact hv

theorem outerTick (e : CallBoundary b s q) {x acc : Word} {mem0 : Memory}
    (h : Counting s t (b+44) x acc mem0) (st : Stable (owned s q) s.mem mem0) :
    ∃ u, Segment b t (outerRound b) u ∧
      Counting s u (if x >>> 7 = 0 then b+56 else b+44) (x >>> 7) (acc+1) mem0 := by
  obtain ⟨ip,live,stk,env,regs,pt,ar,z,d,mem⟩ := h
  have im := loaded e st
  simp [word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6] at ip live stk env pt ar z d mem im
  have other := env
  simp only [ambient,stk,live] at other
  let path : List (Fin 52) := [11, 12, 13]
  have all : Located b t path ∧ trace b t path = outerRound b ∧
      Counting s (roll b t path) (if x >>> 7 = 0 then b+56 else b+44) (x >>> 7) (acc+1) mem0 := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,GSAlloc.ARM64.carryFlag,
      word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,
      outerRound,Counting,ip,live,stk,env,pt,ar,z,d,mem,im,ambient,other,Kept,beq_iff_eq]
    all_goals try split <;> simp_all [ambient]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 2#5 (by decide),keepSmall hi 3#5 (by decide)]
      simpa [State.readReg64,RegFile.read,h31] using regs i hi h29 h30 h31
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

theorem outerLoop (e : CallBoundary b s q) {x acc : Word} {mem0 : Memory} {xs : List Byte}
    (enc : Encoding x xs) (h : Counting s t (b+44) x acc mem0) (st : Stable (owned s q) s.mem mem0) :
    ∃ u, Segment b t (steps (outerRound b) (outerRound b) xs.length) u ∧
      Counting s u (b+56) 0 (acc+word xs.length) mem0 := by
  induction enc generalizing t acc with
  | last w small =>
    obtain ⟨u,sg,d⟩ := outerTick e h st
    rw [if_pos ((zeroShift w).mpr small),(zeroShift w).mpr small] at d
    exact ⟨u,sg,d⟩
  | more w large enc ih =>
    obtain ⟨u,sg,d⟩ := outerTick e h st
    rw [if_neg (mt (zeroShift w).mp large)] at d
    obtain ⟨v,path,hv⟩ := ih d
    refine ⟨v,?_,?_⟩
    · have ne := enc.ne
      rename_i tail
      cases tail with
      | nil => contradiction
      | cons => exact sg.append path
    · rename_i tail
      rw [List.length_cons,Nat.add_comm tail.length,show word (1 + tail.length) =
        1 + word tail.length from BitVec.ofNat_add ..,← BitVec.add_assoc]
      exact hv

end Libp2p.GSRpc.ARM64
