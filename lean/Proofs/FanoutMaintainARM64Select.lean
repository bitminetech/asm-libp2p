import Proofs.FanoutMaintainARM64Invoke

namespace Libp2p.FanoutMaintain.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

structure Selected (c : Call) (s t : State) : Prop extends At c s t (c.base+296) where
  peers : t.readReg64 .x0 = c.a.peers
  column : t.readReg64 .x1 = c.a.column
  transfer : t.readReg64 .x2 = c.a.transfer
  list : t.readReg64 .x3 = c.a.list
  topic : t.readReg64 .x4 = c.a.topic
  limit : t.readReg64 .x5 = (word (FanoutMaintain.limit c.a.q))
  drawn : Drawn c.a t.mem

theorem selectLimit (e : Boundary c s) (h : At c s t (c.base+264))
    (data : Drawn c.a t.mem) (len : t.mem.read64 (c.rangePtr+8) = word (pool c.a.q).length) :
    ∃ u, Segment c.base t (compareEvents c ++ (if (pool c.a.q).length < (deficit c.a.q) then lowerEvents c else [])) u ∧ Selected c s u := by
  have fits : (word (pool c.a.q).length).toNat = (pool c.a.q).length := by
    have := pool_bound c.a.q
    have := e.geometry.count
    rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have boundDegree : deficit c.a.q < 2^64 := by
    have := e.geometry.degree
    unfold deficit goal
    split <;> omega
  have degreeFit : (word (deficit c.a.q)).toNat = (deficit c.a.q) := by
    rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt boundDegree]
  have pc := h.ipAt
  have stack := h.stack
  have live := h.live
  have code := loaded e h.frame
  have peers : peek t.mem (c.frame+16) = c.a.peers := by
    rw [readView]
    exact h.saved.peers
  have r16 := (h.frame).read (c.frame+16) 8 (e.reads (c.frame+16) (.inl (.inr (.inr (.inl rfl)))))
  have column : peek t.mem (c.frame+24) = c.a.column := by
    rw [readView]
    exact h.saved.column
  have r24 := (h.frame).read (c.frame+24) 8 (e.reads (c.frame+24) (.inl (.inr (.inr (.inr (.inl rfl))))))
  have transfer : peek t.mem (c.frame+32) = c.a.transfer := by
    rw [readView]
    exact h.saved.transfer
  have r32 := (h.frame).read (c.frame+32) 8 (e.reads (c.frame+32) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))))
  have list : peek t.mem (c.frame+40) = c.a.list := by
    rw [readView]
    exact h.saved.list
  have r40 := (h.frame).read (c.frame+40) 8 (e.reads (c.frame+40) (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
  have topic : peek t.mem (c.frame+48) = c.a.topic := by
    rw [readView]
    exact h.saved.topic
  have r48 := (h.frame).read (c.frame+48) 8 (e.reads (c.frame+48) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
  have degree : peek t.mem (c.frame+72) = word (deficit c.a.q) := by
    rw [readView]
    exact h.saved.degree
  have r72 := (h.frame).read (c.frame+72) 8 (e.reads (c.frame+72) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))
  have size : peek t.mem (c.frame+88) = word (pool c.a.q).length := by
    rw [readView]
    simpa [Call.rangePtr,BitVec.add_assoc] using len
  have r88 := (h.frame).read (c.frame+88) 8 (e.reads (c.frame+88) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))))
  have align := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  simp [word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29] at pc stack live code peers r16 column r24 transfer r32 list r40 topic r48 degree r72 size r88 align
  have check : ∀ n : Nat, (BitVec.ofNat 64 n).toNat = n % 2^64 := fun n => BitVec.toNat_ofNat n 64
  have f1 := Nat.mod_eq_of_lt boundDegree
  have f2 : (pool c.a.q).length % 2^64 = (pool c.a.q).length := by
    have := pool_bound c.a.q
    have := e.geometry.count
    exact Nat.mod_eq_of_lt (by omega)
  by_cases lt : (pool c.a.q).length < (deficit c.a.q)
  · have ge := Nat.not_le.mpr lt
    let path : List (Fin 91) := [66, 67, 68, 69, 70, 71, 72, 73]
    have run : Located c.base t path ∧ trace c.base t path = (compareEvents c ++ (if (pool c.a.q).length < (deficit c.a.q) then lowerEvents c else [])) := by
      simp [path,trace,Located,roll,
        scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
        State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
        evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
        Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
        kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
        word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
        compareEvents,lowerEvents,limit,lt,ge,check,f1,f2,VarintLength.ARM64.compare_carry,Nat.min_eq_left (Nat.le_of_lt lt),
        pc,stack,live,code,peers,r16,column,r24,transfer,r32,list,r40,topic,r48,degree,r72,size,r88,align]
    let u := roll c.base t path
    have mem : u.mem = t.mem := by simp [u,path,trace,Located,roll,
        scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
        State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
        evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
        Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
        kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
        word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
        compareEvents,lowerEvents,limit,lt,ge,check,f1,f2,VarintLength.ARM64.compare_carry,Nat.min_eq_left (Nat.le_of_lt lt),
        pc,stack,live,code,peers,r16,column,r24,transfer,r32,list,r40,topic,r48,degree,r72,size,r88,align]
    refine ⟨u,run.2 ▸ run.1.run,⟨⟨⟨?_,by rw [mem]; exact h.frame,?_,by rw [mem]; exact h.saved⟩,?_,?_⟩,
      ?_,?_,?_,?_,?_,?_,by rw [mem]; exact data⟩⟩
    · simp [u,path,trace,Located,roll,
        scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
        State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
        evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
        Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
        kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
        word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
        compareEvents,lowerEvents,limit,lt,ge,check,f1,f2,VarintLength.ARM64.compare_carry,Nat.min_eq_left (Nat.le_of_lt lt),
        pc,stack,live,code,peers,r16,column,r24,transfer,r32,list,r40,topic,r48,degree,r72,size,r88,align]
    · refine ⟨by simpa [u,path,trace,Located,roll,
        scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
        State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
        evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
        Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
        kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
        word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
        compareEvents,lowerEvents,limit,lt,ge,check,f1,f2,VarintLength.ARM64.compare_carry,Nat.min_eq_left (Nat.le_of_lt lt),
        pc,stack,live,code,peers,r16,column,r24,transfer,r32,list,r40,topic,r48,degree,r72,size,r88,align] using h.keep.1,?_⟩
      intro j lo hi
      have exclude : ∀ j : BitVec 5, 18 ≤ j.toNat → j.toNat < 29 →
        j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 2#5 ∧ j ≠ 3#5 ∧ j ≠ 4#5 ∧ j ≠ 5#5 ∧ j ≠ 6#5 ∧ j ≠ 7#5 ∧
        j ≠ 8#5 ∧ j ≠ 9#5 ∧ j ≠ 29#5 ∧ j ≠ 30#5 := by decide
      obtain ⟨a,b,d,f,g,k,l,m,n,o,q,r⟩ := exclude j lo hi
      simpa [u,a,b,d,f,g,k,l,m,n,o,q,r,path,trace,Located,roll,
        scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
        State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
        evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
        Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
        kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
        word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
        compareEvents,lowerEvents,limit,lt,ge,check,f1,f2,VarintLength.ARM64.compare_carry,Nat.min_eq_left (Nat.le_of_lt lt),
        pc,stack,live,code,peers,r16,column,r24,transfer,r32,list,r40,topic,r48,degree,r72,size,r88,align] using h.keep.2 j lo hi
    all_goals simp [u,path,trace,Located,roll,
        scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
        State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
        evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
        Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
        kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
        word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
        compareEvents,lowerEvents,limit,lt,ge,check,f1,f2,VarintLength.ARM64.compare_carry,Nat.min_eq_left (Nat.le_of_lt lt),
        pc,stack,live,code,peers,r16,column,r24,transfer,r32,list,r40,topic,r48,degree,r72,size,r88,align]
  · have ge := Nat.le_of_not_lt lt
    let path : List (Fin 91) := [66, 67, 68, 69, 70, 71, 72]
    have run : Located c.base t path ∧ trace c.base t path = (compareEvents c ++ (if (pool c.a.q).length < (deficit c.a.q) then lowerEvents c else [])) := by
      simp [path,trace,Located,roll,
        scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
        State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
        evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
        Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
        kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
        word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
        compareEvents,lowerEvents,limit,lt,ge,check,f1,f2,VarintLength.ARM64.compare_carry,Nat.min_eq_right ge,
        pc,stack,live,code,peers,r16,column,r24,transfer,r32,list,r40,topic,r48,degree,r72,size,r88,align]
    let u := roll c.base t path
    have mem : u.mem = t.mem := by simp [u,path,trace,Located,roll,
        scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
        State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
        evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
        Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
        kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
        word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
        compareEvents,lowerEvents,limit,lt,ge,check,f1,f2,VarintLength.ARM64.compare_carry,Nat.min_eq_right ge,
        pc,stack,live,code,peers,r16,column,r24,transfer,r32,list,r40,topic,r48,degree,r72,size,r88,align]
    refine ⟨u,run.2 ▸ run.1.run,⟨⟨⟨?_,by rw [mem]; exact h.frame,?_,by rw [mem]; exact h.saved⟩,?_,?_⟩,
      ?_,?_,?_,?_,?_,?_,by rw [mem]; exact data⟩⟩
    · simp [u,path,trace,Located,roll,
        scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
        State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
        evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
        Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
        kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
        word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
        compareEvents,lowerEvents,limit,lt,ge,check,f1,f2,VarintLength.ARM64.compare_carry,Nat.min_eq_right ge,
        pc,stack,live,code,peers,r16,column,r24,transfer,r32,list,r40,topic,r48,degree,r72,size,r88,align]
    · refine ⟨by simpa [u,path,trace,Located,roll,
        scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
        State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
        evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
        Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
        kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
        word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
        compareEvents,lowerEvents,limit,lt,ge,check,f1,f2,VarintLength.ARM64.compare_carry,Nat.min_eq_right ge,
        pc,stack,live,code,peers,r16,column,r24,transfer,r32,list,r40,topic,r48,degree,r72,size,r88,align] using h.keep.1,?_⟩
      intro j lo hi
      have exclude : ∀ j : BitVec 5, 18 ≤ j.toNat → j.toNat < 29 →
        j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 2#5 ∧ j ≠ 3#5 ∧ j ≠ 4#5 ∧ j ≠ 5#5 ∧ j ≠ 6#5 ∧ j ≠ 7#5 ∧
        j ≠ 8#5 ∧ j ≠ 9#5 ∧ j ≠ 29#5 ∧ j ≠ 30#5 := by decide
      obtain ⟨a,b,d,f,g,k,l,m,n,o,q,r⟩ := exclude j lo hi
      simpa [u,a,b,d,f,g,k,l,m,n,o,q,r,path,trace,Located,roll,
        scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
        State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
        evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
        Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
        kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
        word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
        compareEvents,lowerEvents,limit,lt,ge,check,f1,f2,VarintLength.ARM64.compare_carry,Nat.min_eq_right ge,
        pc,stack,live,code,peers,r16,column,r24,transfer,r32,list,r40,topic,r48,degree,r72,size,r88,align] using h.keep.2 j lo hi
    all_goals simp [u,path,trace,Located,roll,
        scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
        State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
        evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
        Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
        kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
        word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
        compareEvents,lowerEvents,limit,lt,ge,check,f1,f2,VarintLength.ARM64.compare_carry,Nat.min_eq_right ge,
        pc,stack,live,code,peers,r16,column,r24,transfer,r32,list,r40,topic,r48,degree,r72,size,r88,align]

end Libp2p.FanoutMaintain.ARM64
