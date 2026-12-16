import Proofs.StreamNewARM64Index
namespace Libp2p.StreamNew.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 7500000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)
theorem ownerRest (e : CallBoundary b s q) (h : Stable (Rest s q) (saved s) m)
    (i : Nat) (hi : i+8 ≤ 1680) (x : Word) :
    Stable (Rest s q) (saved s) (Memory.write64 m (ptr s+conn q+word i) x) := by
  rw [←ownerAddr]
  have lim := ownerRange e.valid
  exact h.word (fun _ a => .inr (.inl (subrange _ (fixed e.valid (by omega)) a)))

theorem nextCount (e : CallBoundary b s q) (f : Ready s q m) :
    Memory.read64 (Memory.write64 m (ptr s+conn q+1520) (index q)) (ptr s+conn q+1528) = q.count := by
  refine (skipWrite ?_).trans ((f.ownerRead e 1528 (by decide)).trans e.fields.live)
  have lim := ownerRange e.valid
  change ∀ y, Contains (ptr s+conn q+word 1528) 8 y → ¬Contains (ptr s+conn q+word 1520) 8 y
  rw [←ownerAddr,←ownerAddr]
  exact fun y h g => apart e.valid (by omega) (fixed e.valid (by omega)) _ y g h

def follow (b : Word) (q : Request) :=
  if q.head = -1 then b+260 else b+244

theorem sentinel (x : Word) : x+1#64 = 0#64 ↔ x = 18446744073709551615#64 := by bv_omega

def connectPath : List (Fin 68) := [55,56,57,58,59,60]

theorem connect (e : CallBoundary b s q) (d : Live s t (b+220))
    (mem : t.mem = m) (ready : Ready s q m)
    (x : t.readReg64 .x0 = ptr s)
    (z : t.readReg64 .x3 = index q)
    (c : t.readReg64 .x7 = ptr s+conn q)
    (v : t.readReg64 .x4 = q.head)
    (f : t.readReg64 .x5 = word q.streams.offset) :
    ∃ u, Part b s q (connectPath) t u ∧ Live s u (follow b q) ∧ u.mem = (Memory.write64 (Memory.write64 m (ptr s+conn q+1520) (index q)) (ptr s+conn q+1528) (q.count+1)) ∧
      Stable (Rest s q) (saved s) (Memory.write64 (Memory.write64 m (ptr s+conn q+1520) (index q)) (ptr s+conn q+1528) (q.count+1)) ∧
      u.readReg64 .x0 = ptr s ∧
      u.readReg64 .x3 = index q ∧
      u.readReg64 .x4 = q.head ∧
      u.readReg64 .x5 = word q.streams.offset := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have st := ready.st
  have h1 := ownerRest e st 1520 (by decide) (index q)
  have h2 := ownerRest e h1 1528 (by decide) (q.count+1)
  have g0 := (ownerGrant e st 1520 (by decide)).2
  have g1 := (ownerGrant e h1 1528 (by decide)).1
  have g2 := (ownerGrant e h1 1528 (by decide)).2
  have cnt := nextCount e ready
  have i0 := loaded e (allChanges st)
  have i1 := loaded e (allChanges h1)
  have i2 := loaded e (allChanges h2)
  simp [State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a x z c v f h2 g0 g1 g2 cnt i0 i1 i2
  let path := connectPath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = follow b q ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = (Memory.write64 (Memory.write64 m (ptr s+conn q+1520) (index q)) (ptr s+conn q+1528) (q.count+1)) ∧
      Stable (Rest s q) (saved s) (Memory.write64 (Memory.write64 m (ptr s+conn q+1520) (index q)) (ptr s+conn q+1528) (q.count+1)) ∧
      (roll b t path).readReg64 .x0 = ptr s ∧
      (roll b t path).readReg64 .x3 = index q ∧
      (roll b t path).readReg64 .x4 = q.head ∧
      (roll b t path).readReg64 .x5 = word q.streams.offset := by
    by_cases none : q.head = 18446744073709551615#64 <;> simp [path,connectPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,x,z,c,v,f,h2,g0,g1,g2,cnt,i0,i1,i2,follow,sentinel,none]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (connectPath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    by_cases none : q.head = 18446744073709551615#64 <;> simp [ambient,path,connectPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,x,z,c,v,f,h2,g0,g1,g2,cnt,i0,i1,i2,follow,sentinel,none]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    by_cases none : q.head = 18446744073709551615#64 <;> simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),
      path,connectPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,x,z,c,v,f,h2,g0,g1,g2,cnt,i0,i1,i2,follow,sentinel,none]


end Libp2p.StreamNew.ARM64
