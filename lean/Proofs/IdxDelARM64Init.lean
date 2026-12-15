import Proofs.OnStreamCloseARM64Ready
import Proofs.IdxDelARM64Frame
namespace Libp2p.IdxDel.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}



def entryTrace (b ptr : Word) : List Observation :=
  [(b+20,[]), (b+24,[.read ptr 8]), (b+28,[])]

def basisTrace (b : Word) : List Observation :=
  [(b+32,[]), (b+36,[]), (b+40,[]), (b+44,[])]

def primeTrace (b : Word) : List Observation :=
  [(b+48,[]), (b+52,[])]

def RowReady (b : Word) (s : State) (q : Request) (h j : Word) (x : Entry) (t : State) :=
  Frame (b+32) s q h j t ∧ t.readReg64 .x8 = word x.index ∧
  t.readReg64 .x9 = row (input s) q x+8 ∧ t.readReg64 .x10 = word x.length

def BasisReady (b : Word) (s : State) (q : Request) (h j : Word) (x : Entry) (t : State) :=
  Frame (b+48) s q h j t ∧ t.readReg64 .x8 = word x.index ∧
  t.readReg64 .x9 = row (input s) q x+8 ∧ t.readReg64 .x10 = word x.length ∧
  t.readReg64 .x11 = Hash.offsetBasis

theorem loadEntry (e : CallBoundary b s q) {x : Entry} (hx : x ∈ q.target :: q.entries)
    {h j : Word} (inv : HashStart s q h j x t b) (st : Stable (owned s q) s.mem t.mem)
    (len : s.mem.read64 (row (input s) q x) = word x.length) :
    ∃ u, Segment b t (entryTrace b (row (input s) q x)) u ∧
      RowReady b s q h j x u ∧ u.mem = t.mem := by
  obtain ⟨⟨pc,live,kept,idx,key,table,slots,target,stride,lr,regs,hole,cur⟩,num⟩ := inv
  have im := loaded e st
  have length := (readRow e st hx).trans len
  have baseEq : word x.index * word q.stride + (input s) = row (input s) q x := by
    rw [row,word,BitVec.ofNat_mul,BitVec.add_comm]
  have grantR := st.2.1 _ _ (e.rows x hx).1
  let xs : List (Fin 65) := [5, 6, 7]
  have check : Located b t xs ∧ trace b t xs = entryTrace b (row (input s) q x) ∧
      RowReady b s q h j x (roll b t xs) ∧ (roll b t xs).mem = t.mem := by
    all_goals simp [ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read] at idx key table slots target stride lr hole cur im num length baseEq grantR
    all_goals simp [ambient,live] at kept
    all_goals have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    all_goals simp (config := {decide := true}) [Frame,xs,trace,Located,roll,scalar,r64,address,accesses,instructions,extendVal,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.setPState,RegFile.read,RegFile.write,Reg.lr,ambient,allowed,
      ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,BitVec.add_assoc,pc,live,kept,idx,key,table,slots,target,stride,lr,hole,cur,im,num,length,baseEq,grantR,entryTrace,RowReady]
    all_goals try
      intro jj hj
      have saved := regs jj hj
      simp [State.readReg64,RegFile.read] at saved
      try simp only [ite_false,keepReg jj hj 0#5 (by decide),keepReg jj hj 1#5 (by decide),keepReg jj hj 2#5 (by decide),keepReg jj hj 3#5 (by decide),keepReg jj hj 4#5 (by decide),keepReg jj hj 5#5 (by decide),keepReg jj hj 6#5 (by decide),keepReg jj hj 7#5 (by decide),keepReg jj hj 8#5 (by decide),keepReg jj hj 9#5 (by decide),keepReg jj hj 10#5 (by decide),keepReg jj hj 11#5 (by decide),keepReg jj hj 12#5 (by decide),keepReg jj hj 13#5 (by decide),keepReg jj hj 14#5 (by decide),keepReg jj hj 15#5 (by decide)]
      exact saved
  obtain ⟨loc,tr,ready⟩ := check
  have step := loc.run
  rw [tr] at step
  exact ⟨_,step,ready⟩


def BasisAt (pc : Word) (s : State) (q : Request) (h j : Word) (x : Entry) (w : Word) (t : State) :=
  Frame pc s q h j t ∧ t.readReg64 .x8 = word x.index ∧
  t.readReg64 .x9 = row (input s) q x+8 ∧ t.readReg64 .x10 = word x.length ∧
  t.readReg64 .x11 = w

def basis1Trace (b : Word) : List Observation :=
  [(b+32,[]), (b+36,[])]

theorem makeBasis1 (e : CallBoundary b s q) {x : Entry} {h j : Word}
    (inv : RowReady b s q h j x t) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment b t (basis1Trace b) u ∧
      BasisAt (b+40) s q h j x 0x84222325 u ∧ u.mem = t.mem := by
  obtain ⟨⟨pc,live,kept,idx,key,table,slots,target,stride,lr,regs,hole,cur⟩,num,addr,len⟩ := inv
  have im := loaded e st
  let xs : List (Fin 65) := [8, 9]
  have check : Located b t xs ∧ trace b t xs = basis1Trace b ∧
      BasisAt (b+40) s q h j x 0x84222325 (roll b t xs) ∧ (roll b t xs).mem = t.mem := by
    all_goals simp [ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read] at idx key table slots target stride lr hole cur im num addr len
    all_goals simp [ambient,live] at kept
    all_goals have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    all_goals simp (config := {decide := true}) [Frame,xs,trace,Located,roll,scalar,r64,address,accesses,instructions,extendVal,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.setPState,RegFile.read,RegFile.write,Reg.lr,ambient,allowed,
      ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,BitVec.add_assoc,pc,live,kept,idx,key,table,slots,target,stride,lr,hole,cur,im,num,addr,len,basis1Trace,BasisAt,BasisReady,Hash.offsetBasis]
    all_goals try
      intro jj hj
      have saved := regs jj hj
      simp [State.readReg64,RegFile.read] at saved
      try simp only [ite_false,keepReg jj hj 0#5 (by decide),keepReg jj hj 1#5 (by decide),keepReg jj hj 2#5 (by decide),keepReg jj hj 3#5 (by decide),keepReg jj hj 4#5 (by decide),keepReg jj hj 5#5 (by decide),keepReg jj hj 6#5 (by decide),keepReg jj hj 7#5 (by decide),keepReg jj hj 8#5 (by decide),keepReg jj hj 9#5 (by decide),keepReg jj hj 10#5 (by decide),keepReg jj hj 11#5 (by decide),keepReg jj hj 12#5 (by decide),keepReg jj hj 13#5 (by decide),keepReg jj hj 14#5 (by decide),keepReg jj hj 15#5 (by decide)]
      exact saved
  obtain ⟨loc,tr,ready⟩ := check
  have step := loc.run
  rw [tr] at step
  exact ⟨_,step,ready⟩

def basis2Trace (b : Word) : List Observation :=
  [(b+40,[])]

theorem makeBasis2 (e : CallBoundary b s q) {x : Entry} {h j : Word}
    (inv : BasisAt (b+40) s q h j x 0x84222325 t) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment b t (basis2Trace b) u ∧
      BasisAt (b+44) s q h j x 0x9ce484222325 u ∧ u.mem = t.mem := by
  obtain ⟨⟨pc,live,kept,idx,key,table,slots,target,stride,lr,regs,hole,cur⟩,num,addr,len,acc⟩ := inv
  have im := loaded e st
  let xs : List (Fin 65) := [10]
  have check : Located b t xs ∧ trace b t xs = basis2Trace b ∧
      BasisAt (b+44) s q h j x 0x9ce484222325 (roll b t xs) ∧ (roll b t xs).mem = t.mem := by
    all_goals simp [ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read] at idx key table slots target stride lr hole cur im num addr len acc
    all_goals simp [ambient,live] at kept
    all_goals have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    all_goals simp (config := {decide := true}) [Frame,xs,trace,Located,roll,scalar,r64,address,accesses,instructions,extendVal,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.setPState,RegFile.read,RegFile.write,Reg.lr,ambient,allowed,
      ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,BitVec.add_assoc,pc,live,kept,idx,key,table,slots,target,stride,lr,hole,cur,im,num,addr,len,acc,basis2Trace,BasisAt,BasisReady,Hash.offsetBasis]
    all_goals try
      intro jj hj
      have saved := regs jj hj
      simp [State.readReg64,RegFile.read] at saved
      try simp only [ite_false,keepReg jj hj 0#5 (by decide),keepReg jj hj 1#5 (by decide),keepReg jj hj 2#5 (by decide),keepReg jj hj 3#5 (by decide),keepReg jj hj 4#5 (by decide),keepReg jj hj 5#5 (by decide),keepReg jj hj 6#5 (by decide),keepReg jj hj 7#5 (by decide),keepReg jj hj 8#5 (by decide),keepReg jj hj 9#5 (by decide),keepReg jj hj 10#5 (by decide),keepReg jj hj 11#5 (by decide),keepReg jj hj 12#5 (by decide),keepReg jj hj 13#5 (by decide),keepReg jj hj 14#5 (by decide),keepReg jj hj 15#5 (by decide)]
      exact saved
  obtain ⟨loc,tr,ready⟩ := check
  have step := loc.run
  rw [tr] at step
  exact ⟨_,step,ready⟩

def basis3Trace (b : Word) : List Observation :=
  [(b+44,[])]

theorem makeBasis3 (e : CallBoundary b s q) {x : Entry} {h j : Word}
    (inv : BasisAt (b+44) s q h j x 0x9ce484222325 t) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment b t (basis3Trace b) u ∧
      BasisReady b s q h j x u ∧ u.mem = t.mem := by
  obtain ⟨⟨pc,live,kept,idx,key,table,slots,target,stride,lr,regs,hole,cur⟩,num,addr,len,acc⟩ := inv
  have im := loaded e st
  let xs : List (Fin 65) := [11]
  have check : Located b t xs ∧ trace b t xs = basis3Trace b ∧
      BasisReady b s q h j x (roll b t xs) ∧ (roll b t xs).mem = t.mem := by
    all_goals simp [ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read] at idx key table slots target stride lr hole cur im num addr len acc
    all_goals simp [ambient,live] at kept
    all_goals have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    all_goals simp (config := {decide := true}) [Frame,xs,trace,Located,roll,scalar,r64,address,accesses,instructions,extendVal,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.setPState,RegFile.read,RegFile.write,Reg.lr,ambient,allowed,
      ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,BitVec.add_assoc,pc,live,kept,idx,key,table,slots,target,stride,lr,hole,cur,im,num,addr,len,acc,basis3Trace,BasisAt,BasisReady,Hash.offsetBasis]
    all_goals try
      intro jj hj
      have saved := regs jj hj
      simp [State.readReg64,RegFile.read] at saved
      try simp only [ite_false,keepReg jj hj 0#5 (by decide),keepReg jj hj 1#5 (by decide),keepReg jj hj 2#5 (by decide),keepReg jj hj 3#5 (by decide),keepReg jj hj 4#5 (by decide),keepReg jj hj 5#5 (by decide),keepReg jj hj 6#5 (by decide),keepReg jj hj 7#5 (by decide),keepReg jj hj 8#5 (by decide),keepReg jj hj 9#5 (by decide),keepReg jj hj 10#5 (by decide),keepReg jj hj 11#5 (by decide),keepReg jj hj 12#5 (by decide),keepReg jj hj 13#5 (by decide),keepReg jj hj 14#5 (by decide),keepReg jj hj 15#5 (by decide)]
      exact saved
  obtain ⟨loc,tr,ready⟩ := check
  have step := loc.run
  rw [tr] at step
  exact ⟨_,step,ready⟩
theorem basisInit (e : CallBoundary b s q) {x : Entry} {h j : Word}
    (inv : RowReady b s q h j x t) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment b t (basisTrace b) u ∧
      BasisReady b s q h j x u ∧ u.mem = t.mem := by
  obtain ⟨v,g,rv,mv⟩ := makeBasis1 e inv st
  obtain ⟨w,l,bw,mw⟩ := makeBasis2 e rv (by rwa [mv])
  obtain ⟨u,k,ready,mu⟩ := makeBasis3 e bw (by rwa [mw,mv])
  exact ⟨u,(g.append l).append k,ready,mu.trans (mw.trans mv)⟩

theorem primeInit (e : CallBoundary b s q) {x : Entry} {h j : Word}
    (inv : BasisReady b s q h j x t) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment b t (primeTrace b) u ∧
      Mixing s q h j x (row (input s) q x+8) Hash.offsetBasis x.length u b ∧ u.mem = t.mem := by
  obtain ⟨⟨pc,live,kept,idx,key,table,slots,target,stride,lr,regs,hole,cur⟩,num,addr,len,acc⟩ := inv
  have im := loaded e st
  let xs : List (Fin 65) := [12, 13]
  have check : Located b t xs ∧ trace b t xs = primeTrace b ∧
      Mixing s q h j x (row (input s) q x+8) Hash.offsetBasis x.length (roll b t xs) b ∧ (roll b t xs).mem = t.mem := by
    all_goals simp [ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read] at idx key table slots target stride lr hole cur im num addr len acc
    all_goals simp [ambient,live] at kept
    all_goals have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    all_goals simp (config := {decide := true}) [Frame,xs,trace,Located,roll,scalar,r64,address,accesses,instructions,extendVal,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.setPState,RegFile.read,RegFile.write,Reg.lr,ambient,allowed,
      ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,BitVec.add_assoc,pc,live,kept,idx,key,table,slots,target,stride,lr,hole,cur,im,num,addr,len,acc,primeTrace,BasisReady,Mixing,Hash.prime,Hash.offsetBasis]
    all_goals try
      intro jj hj
      have saved := regs jj hj
      simp [State.readReg64,RegFile.read] at saved
      try simp only [ite_false,keepReg jj hj 0#5 (by decide),keepReg jj hj 1#5 (by decide),keepReg jj hj 2#5 (by decide),keepReg jj hj 3#5 (by decide),keepReg jj hj 4#5 (by decide),keepReg jj hj 5#5 (by decide),keepReg jj hj 6#5 (by decide),keepReg jj hj 7#5 (by decide),keepReg jj hj 8#5 (by decide),keepReg jj hj 9#5 (by decide),keepReg jj hj 10#5 (by decide),keepReg jj hj 11#5 (by decide),keepReg jj hj 12#5 (by decide),keepReg jj hj 13#5 (by decide),keepReg jj hj 14#5 (by decide),keepReg jj hj 15#5 (by decide)]
      exact saved
  obtain ⟨loc,tr,ready⟩ := check
  have step := loc.run
  rw [tr] at step
  exact ⟨_,step,ready⟩
theorem initHash (e : CallBoundary b s q) {x : Entry} (hx : x ∈ q.target :: q.entries)
    {h j : Word} (inv : HashStart s q h j x t b) (st : Stable (owned s q) s.mem t.mem)
    (len : s.mem.read64 (row (input s) q x) = word x.length) :
    ∃ u, Segment b t (initTrace b (row (input s) q x)) u ∧
      Mixing s q h j x (row (input s) q x+8) Hash.offsetBasis x.length u b ∧ u.mem = t.mem := by
  obtain ⟨v,load,rv,mv⟩ := loadEntry e hx inv st len
  obtain ⟨w,basis,bw,mw⟩ := basisInit e rv (by rwa [mv])
  obtain ⟨u,prime,ready,mu⟩ := primeInit e bw (by rwa [mw,mv])
  exact ⟨u,(load.append basis).append prime,ready,mu.trans (mw.trans mv)⟩

end Libp2p.IdxDel.ARM64
