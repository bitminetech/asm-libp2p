import Proofs.PeerTopicARM64Loop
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


theorem short (e : CallBoundary b s q) (hf : ¬fits q) :
    ∃ u, Segment b s (events b s q) u ∧ Preserved s u ∧ u.readReg64 .x0 = 1 ∧ u.mem = s.mem := by
  obtain ⟨sz,off,cnt,len,hd,flag⟩ := e.fields
  have test : word (room q) < word (size q) :=
    Classical.byContradiction (mt (enough e.valid).mp hf)
  have masked : (word q.n + 47#64) &&& 18446744073709551608#64 = word (size q) := mask e.valid
  let xs : List (Fin 36) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 34, 35]
  have g0 := e.name
  have g1 := e.offset
  have g2 := e.count
  have g3 := e.extent
  have check : Located b s xs ∧ trace b s xs = events b s q ∧
      Preserved s (roll b s xs) ∧ (roll b s xs).readReg64 .x0 = 1 ∧ (roll b s xs).mem = s.mem := by
    simp [ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,tail] at sz off cnt len g0 g1 g2 g3
    have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    simp [Inv,Preserved,xs,events,pre,hf,header,trace,Located,roll,scalar,r64,address,accesses,instructions,extendVal,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.setPState,RegFile.read,RegFile.write,Reg.lr,ambient,allowed,
      ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,
      e.start,e.running,e.code,masked,roomEq e.valid,test,destination,counted,sz,off,cnt,len,g0,g1,g2,g3,tail,(show word 0 = 0#64 by rfl)]
    all_goals intro i hi; simp [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide)]
  obtain ⟨loc,tr,out⟩ := check
  exact ⟨_,tr ▸ loc.run,out⟩

theorem ready (e : CallBoundary b s q) (hf : fits q) :
    ∃ u, Segment b s (pre b s q) u ∧ Inv b s q 0 u ∧ u.mem = header Memory.write64 (ptr s) q s.mem := by
  obtain ⟨sz,off,cnt,len,hd,flag⟩ := e.fields
  have test : ¬word (room q) < word (size q) :=
    (enough e.valid).mpr hf
  have masked : (word q.n + 47#64) &&& 18446744073709551608#64 = word (size q) := mask e.valid
  let xs : List (Fin 36) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]
  have g0 := e.name
  have g1 := e.offset
  have g2 := e.count
  have g3 := e.extent
  have g4 := e.handle
  have g5 := e.flag
  have st0 := initial s q
  have st1 := storeStable hf st0 (x:=(ptr s)+16) (by simp [headerWords]) (word (q.count+size q))
  have im1 := loaded e st1
  have grant0 := (st0.2.2.1 _ _).trans (e.countW hf)
  have st2 := storeStable hf st1 (x:=(dest (ptr s) q)) (by simp [headerWords]) (word (size q))
  have im2 := loaded e st2
  have grant1 := (st1.2.2.1 _ _).trans (e.sizeW hf)
  have st3 := storeStable hf st2 (x:=(dest (ptr s) q)+8) (by simp [headerWords]) (19)
  have im3 := loaded e st3
  have grant2 := (st2.2.2.1 _ _).trans (e.kindW hf)
  have st4 := storeStable hf st3 (x:=(dest (ptr s) q)+16) (by simp [headerWords]) (q.handle)
  have im4 := loaded e st4
  have grant3 := (st3.2.2.1 _ _).trans (e.handleW hf)
  have st5 := storeStable hf st4 (x:=(dest (ptr s) q)+24) (by simp [headerWords]) (q.subscribed)
  have im5 := loaded e st5
  have grant4 := (st4.2.2.1 _ _).trans (e.flagW hf)
  have st6 := storeStable hf st5 (x:=tail (ptr s) q) (by simp [headerWords]) (0)
  have im6 := loaded e st6
  have grant5 := (st5.2.2.1 _ _).trans (e.padW hf)
  have st7 := storeStable hf st6 (x:=(dest (ptr s) q)+32) (by simp [headerWords]) (word q.n)
  have im7 := loaded e st7
  have grant6 := (st6.2.2.1 _ _).trans (e.lengthW hf)
  have check : Located b s xs ∧ trace b s xs = pre b s q ∧
      Inv b s q 0 (roll b s xs) ∧ (roll b s xs).mem = header Memory.write64 (ptr s) q s.mem := by
    simp [ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,tail] at sz off cnt len hd flag g0 g1 g2 g3 g4 g5 im1 im2 im3 im4 im5 im6 im7 grant0 grant1 grant2 grant3 grant4 grant5 grant6
    have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    simp [Inv,Preserved,xs,events,pre,hf,header,trace,Located,roll,scalar,r64,address,accesses,instructions,extendVal,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.setPState,RegFile.read,RegFile.write,Reg.lr,ambient,allowed,
      ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,
      e.start,e.running,e.code,masked,roomEq e.valid,test,destination,counted,sz,off,cnt,len,hd,flag,g0,g1,g2,g3,g4,g5,im1,im2,im3,im4,im5,im6,im7,grant0,grant1,grant2,grant3,grant4,grant5,grant6,tail,(show word 0 = 0#64 by rfl)]
    all_goals intro i hi; simp [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide)]
  obtain ⟨loc,tr,out⟩ := check
  exact ⟨_,tr ▸ loc.run,out⟩

end Libp2p.PeerTopic.ARM64
