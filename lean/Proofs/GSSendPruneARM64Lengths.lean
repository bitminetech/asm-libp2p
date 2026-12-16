import Models.GSSendPruneARM64Run
import Proofs.GSSendPruneARM64Init
namespace Libp2p.GSSendPrune.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

open GSRpc (Encoding steps zeroShift)
variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open SeenFind (AtByte)

def Counting (s t : State) (pc x y : Word) (m : Memory) :=
  t.pc = pc ∧ t.status = .Running ∧ t.sp = frame s ∧ ambient t = ambient {s with sp := frame s} ∧
    Kept s t ∧ t.readReg64 .x29 = frame s ∧ ptr t = ptr s ∧ arg t = arg s ∧
    t.readReg64 .x2 = x ∧ t.readReg64 .x3 = y ∧ t.mem = m

theorem beginHeader (e : CallBoundary b s q) :
    ∃ t, Segment b s (initial b s q) t ∧ Counting s t (b+32) (count q) ((count q)+1) (spills s) := by
  have first := initialTopic e
  have length := initialCount e
  have h := (e.request 48 (by decide) (by decide)).1
  have g5 := (spilled s).2.1 _ _ e.topicRead
  have im := loaded e (widen (spilled s) (fun _ z => .inl z))

  have pair := changed (changed (unchanged s.mem (localBytes s)) (frame s) (s.readReg64 .x29)
    (fun _ z => stackBase z)) (frame s+8) (s.readReg64 .lr) (fun _ z => stackRange (j:=8) (by decide) z)
  have st := changed pair (frame s+16) (ptr s) (fun _ z => stackRange (j:=16) (by decide) z)
  have im0 := loaded e (widen pair (fun _ z => .inl z))
  have im1 := loaded e (widen st (fun _ z => .inl z))
  have g0 := (e.stack 0 (by decide)).2
  have g1 := (e.stack 8 (by decide)).2
  have g2 := (pair.2.2.1 _ _).trans (e.stack 16 (by decide)).2
  have g3 := (st.2.2.1 _ _).trans (e.stack 24 (by decide)).2
  have g4 := (spilled s).2.1 _ _ h
  have al := spAlignedOf s e.stackAlignment
  have sp := spAlignedOf ({s with sp := frame s} : State) (alignment e).1
  simp [topicSlot,word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6] at length g5 im im0 im1 first g0 g1 g2 g3 g4 al sp
  let path : List (Fin 90) := [0, 1, 2, 3, 4, 5, 6, 7]
  have all : Located b s path ∧ trace b s path = initial b s q ∧
      Counting s (roll b s path) (b+32) (count q) ((count q)+1) (spills s) := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,GSAlloc.ARM64.carryFlag,
      topicSlot,word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,
      e.code,e.start,e.running,ambient,Kept,initial,Counting,length,g5,im,im0,im1,first,g0,g1,g2,g3,g4,al,sp]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 0#5 (by decide),keepSmall hi 1#5 (by decide),keepSmall hi 2#5 (by decide),keepSmall hi 3#5 (by decide)]
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

theorem innerTick (e : CallBoundary b s q) {x acc : Word} {mem0 : Memory}
    (h : Counting s t (b+32) x acc mem0) (st : Stable (owned s q) s.mem mem0) :
    ∃ u, Segment b t (innerRound b) u ∧
      Counting s u (if x >>> 7 = 0 then b+44 else b+32) (x >>> 7) (acc+1) mem0 := by
  obtain ⟨ip,live,stk,env,regs,fp,pt,ar,z,d,mem⟩ := h
  have im := loaded e st
  simp [topicSlot,word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6] at ip live stk env fp pt ar z d mem im
  have other := env
  simp only [ambient,stk,live] at other
  let path : List (Fin 90) := [8, 9, 10]
  have all : Located b t path ∧ trace b t path = innerRound b ∧
      Counting s (roll b t path) (if x >>> 7 = 0 then b+44 else b+32) (x >>> 7) (acc+1) mem0 := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,GSAlloc.ARM64.carryFlag,
      topicSlot,word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,
      innerRound,Counting,ip,live,stk,env,fp,pt,ar,z,d,mem,im,ambient,other,Kept,beq_iff_eq]
    all_goals try split <;> simp_all [ambient]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 2#5 (by decide),keepSmall hi 3#5 (by decide)]
      simpa [State.readReg64,RegFile.read,h31] using regs i hi h29 h30 h31
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

theorem innerLoop (e : CallBoundary b s q) {x acc : Word} {mem0 : Memory} {xs : List Byte}
    (enc : Encoding x xs) (h : Counting s t (b+32) x acc mem0) (st : Stable (owned s q) s.mem mem0) :
    ∃ u, Segment b t (steps (innerRound b) (innerRound b) xs.length) u ∧
      Counting s u (b+44) 0 (acc+word xs.length) mem0 := by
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

theorem backoffTick (e : CallBoundary b s q) {x acc : Word} {mem0 : Memory}
    (h : Counting s t (b+52) x acc mem0) (st : Stable (owned s q) s.mem mem0) :
    ∃ u, Segment b t (backoffRound b) u ∧
      Counting s u (if x >>> 7 = 0 then b+64 else b+52) (x >>> 7) (acc+1) mem0 := by
  obtain ⟨ip,live,stk,env,regs,fp,pt,ar,z,d,mem⟩ := h
  have im := loaded e st
  simp [topicSlot,word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6] at ip live stk env fp pt ar z d mem im
  have other := env
  simp only [ambient,stk,live] at other
  let path : List (Fin 90) := [13, 14, 15]
  have all : Located b t path ∧ trace b t path = backoffRound b ∧
      Counting s (roll b t path) (if x >>> 7 = 0 then b+64 else b+52) (x >>> 7) (acc+1) mem0 := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,GSAlloc.ARM64.carryFlag,
      topicSlot,word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,
      backoffRound,Counting,ip,live,stk,env,fp,pt,ar,z,d,mem,im,ambient,other,Kept,beq_iff_eq]
    all_goals try split <;> simp_all [ambient]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 2#5 (by decide),keepSmall hi 3#5 (by decide)]
      simpa [State.readReg64,RegFile.read,h31] using regs i hi h29 h30 h31
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

theorem backoffLoop (e : CallBoundary b s q) {x acc : Word} {mem0 : Memory} {xs : List Byte}
    (enc : Encoding x xs) (h : Counting s t (b+52) x acc mem0) (st : Stable (owned s q) s.mem mem0) :
    ∃ u, Segment b t (steps (backoffRound b) (backoffRound b) xs.length) u ∧
      Counting s u (b+64) 0 (acc+word xs.length) mem0 := by
  induction enc generalizing t acc with
  | last w small =>
    obtain ⟨u,sg,d⟩ := backoffTick e h st
    rw [if_pos ((zeroShift w).mpr small),(zeroShift w).mpr small] at d
    exact ⟨u,sg,d⟩
  | more w large enc ih =>
    obtain ⟨u,sg,d⟩ := backoffTick e h st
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
    (h : Counting s t (b+76) x acc mem0) (st : Stable (owned s q) s.mem mem0) :
    ∃ u, Segment b t (outerRound b) u ∧
      Counting s u (if x >>> 7 = 0 then b+88 else b+76) (x >>> 7) (acc+1) mem0 := by
  obtain ⟨ip,live,stk,env,regs,fp,pt,ar,z,d,mem⟩ := h
  have im := loaded e st
  simp [topicSlot,word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6] at ip live stk env fp pt ar z d mem im
  have other := env
  simp only [ambient,stk,live] at other
  let path : List (Fin 90) := [19, 20, 21]
  have all : Located b t path ∧ trace b t path = outerRound b ∧
      Counting s (roll b t path) (if x >>> 7 = 0 then b+88 else b+76) (x >>> 7) (acc+1) mem0 := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,GSAlloc.ARM64.carryFlag,
      topicSlot,word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,
      outerRound,Counting,ip,live,stk,env,fp,pt,ar,z,d,mem,im,ambient,other,Kept,beq_iff_eq]
    all_goals try split <;> simp_all [ambient]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 2#5 (by decide),keepSmall hi 3#5 (by decide)]
      simpa [State.readReg64,RegFile.read,h31] using regs i hi h29 h30 h31
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

theorem outerLoop (e : CallBoundary b s q) {x acc : Word} {mem0 : Memory} {xs : List Byte}
    (enc : Encoding x xs) (h : Counting s t (b+76) x acc mem0) (st : Stable (owned s q) s.mem mem0) :
    ∃ u, Segment b t (steps (outerRound b) (outerRound b) xs.length) u ∧
      Counting s u (b+88) 0 (acc+word xs.length) mem0 := by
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

end Libp2p.GSSendPrune.ARM64
