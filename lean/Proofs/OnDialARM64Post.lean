import Proofs.OnDialARM64Loop
namespace Libp2p.OnDial.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)




theorem copyRun (e : CallBoundary b s q) (nz : offset q ≠ 0)
    (k : Nat) (hk : k ≤ q.idLen) (d : Live s t (b+168)) (mem : t.mem = m)
    (h : Stable (Rest s q) (ins s) m) (r0 : t.readReg64 .x0 = ptr s) (r1 : t.readReg64 .x1 = arg s) (r2 : t.readReg64 .x2 = out s) (r3 : t.readReg64 .x3 = offset q) (r4 : t.readReg64 .x4 = word q.count) (r5 : t.readReg64 .x5 = cursor (out s) q) (r6 : t.readReg64 .x6 = word (room q)) (rowPtr : t.readReg64 .x8 = row (ptr s) q) (src : t.readReg64 .x10 = arg s+64) (dst : t.readReg64 .x11 = row (ptr s) q+80)
    (count : t.readReg64 .x9 = word k) :
    ∃ u, Chain b s q t u (copying k) ∧ Live s u (b+188) ∧
      u.mem = copyID Memory.write8 (ptr s) q k m ∧ u.readReg64 .x0 = ptr s ∧ u.readReg64 .x1 = arg s ∧ u.readReg64 .x2 = out s ∧ u.readReg64 .x3 = offset q ∧ u.readReg64 .x4 = word q.count ∧ u.readReg64 .x5 = cursor (out s) q ∧ u.readReg64 .x6 = word (room q) ∧ u.readReg64 .x8 = row (ptr s) q := by
  induction k generalizing t m with
  | zero =>
    obtain ⟨u,run,l,val,rest⟩ := stopLoop e d mem h r0 r1 r2 r3 r4 r5 r6 rowPtr count
    exact ⟨u,⟨u,run,rfl⟩,l,val,rest⟩
  | succ k ih =>
    obtain ⟨u,run,l,val,g0,g1,g2,g3,g4,g5,g6,gowPtg,xs,xd,next⟩ :=
      copyOne e d mem h r0 r1 r2 r3 r4 r5 r6 rowPtr nz k hk src dst count
    obtain ⟨v,chain,rest⟩ := ih (by omega) l val (writeID e nz h k hk) g0 g1 g2 g3 g4 g5 g6 gowPtg xs xd next
    exact ⟨v,⟨u,run,chain⟩,rest⟩

theorem join {x : State} {xs ys : List Block}
    (l : Chain b s q t u xs) (d : Chain b s q u x ys) :
    Chain b s q t x (xs ++ ys) := by
  induction xs generalizing t with
  | nil => change t = u at l; subst t; exact d
  | cons k xs ih =>
    obtain ⟨z,a,g⟩ := l
    exact ⟨z,a,ih g⟩

theorem transport (e : CallBoundary b s q) (d : Live s t (b+188)) (mem : t.mem = configured b s q)
    (h : Stable (Rest s q) (ins s) (configured b s q)) (r0 : t.readReg64 .x0 = ptr s) (r1 : t.readReg64 .x1 = arg s) (r2 : t.readReg64 .x2 = out s) (r3 : t.readReg64 .x3 = offset q) (r4 : t.readReg64 .x4 = word q.count) (r5 : t.readReg64 .x5 = cursor (out s) q) (r6 : t.readReg64 .x6 = word (room q)) (rowPtr : t.readReg64 .x8 = row (ptr s) q) :
    ∃ u, Part b s q (checkPath) t u ∧ Live s u (if q.transport = 0 then b+216 else b+196) ∧ u.mem = configured b s q ∧ u.readReg64 .x0 = ptr s ∧ u.readReg64 .x1 = arg s ∧ u.readReg64 .x2 = out s ∧ u.readReg64 .x3 = offset q ∧ u.readReg64 .x4 = word q.count ∧ u.readReg64 .x5 = cursor (out s) q ∧ u.readReg64 .x6 = word (room q) ∧ u.readReg64 .x8 = row (ptr s) q := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have im := loaded e (allChanges h)
  have mode := (eventRead e h 112 (by decide)).trans e.fields.transport
  have rd := (allChanges h).2.1 _ _ (e.eventR 112 (by decide))

  simp [row,State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a im mode rd r0 r1 r2 r3 r4 r5 r6 rowPtr
  let path := checkPath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = (if q.transport = 0 then b+216 else b+196) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = configured b s q ∧ (roll b t path).readReg64 .x0 = ptr s ∧ (roll b t path).readReg64 .x1 = arg s ∧ (roll b t path).readReg64 .x2 = out s ∧ (roll b t path).readReg64 .x3 = offset q ∧ (roll b t path).readReg64 .x4 = word q.count ∧ (roll b t path).readReg64 .x5 = cursor (out s) q ∧ (roll b t path).readReg64 .x6 = word (room q) ∧ (roll b t path).readReg64 .x8 = row (ptr s) q := by
    by_cases z : q.transport = 0#64 <;> simp [path,checkPath,Located,trace,event,eventAt,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,mode,rd,r0,r1,r2,r3,r4,r5,r6,rowPtr,row,z]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part AtIndex
    rw [← show trace b t (checkPath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    by_cases z : q.transport = 0#64 <;> simp [ambient,path,checkPath,Located,trace,event,eventAt,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,mode,rd,r0,r1,r2,r3,r4,r5,r6,rowPtr,row,z]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    by_cases z : q.transport = 0#64 <;> simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),keepReg i hi 12#5 (by decide),keepReg i hi 13#5 (by decide),keepReg i hi 14#5 (by decide),keepReg i hi 15#5 (by decide),
      path,checkPath,Located,trace,event,eventAt,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,mode,rd,r0,r1,r2,r3,r4,r5,r6,rowPtr,row,z]

theorem markPending (e : CallBoundary b s q) (d : Live s t (b+196)) (mem : t.mem = configured b s q)
    (h : Stable (Rest s q) (ins s) (configured b s q)) (nz : offset q ≠ 0)
    (r1 : t.readReg64 .x1 = arg s) (rowPtr : t.readReg64 .x8 = row (ptr s) q) :
    ∃ u, Part b s q (quicPath) t u ∧ Live s u (b+312) ∧ u.mem = pending Memory.write64 (ptr s) q (configured b s q) := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have im := loaded e (allChanges h)
  have w0 := ((allChanges h).2.2.1 _ _).trans ((rowRights e nz 8 (by decide)).2)
  have h0 := writeRow e nz h 8 (by decide) 3073
  have i0 := loaded e (allChanges h0)
  have socket := (eventRead e h0 120 (by decide)).trans e.fields.socket
  have rd := (allChanges h0).2.1 _ _ (e.eventR 120 (by decide))
  have w1 := ((allChanges h0).2.2.1 _ _).trans ((rowRights e nz 1672 (by decide)).2)
  have h1 := writeRow e nz h0 1672 (by decide) q.socket
  have last := loaded e (allChanges h1)

  simp [row,State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a im rd r1 rowPtr w0 i0 socket w1 last
  let path := quicPath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = (b+312) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = pending Memory.write64 (ptr s) q (configured b s q) := by
    simp [path,quicPath,Located,trace,event,eventAt,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,rd,r1,rowPtr,w0,i0,socket,w1,last,row,pending]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part AtIndex
    rw [← show trace b t (quicPath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    simp [ambient,path,quicPath,Located,trace,event,eventAt,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,rd,r1,rowPtr,w0,i0,socket,w1,last,row,pending]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),keepReg i hi 12#5 (by decide),keepReg i hi 13#5 (by decide),keepReg i hi 14#5 (by decide),keepReg i hi 15#5 (by decide),
      path,quicPath,Located,trace,event,eventAt,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,rd,r1,rowPtr,w0,i0,socket,w1,last,row,pending]


theorem pendingSafe (e : CallBoundary b s q) (nz : offset q ≠ 0)
    (h : Stable (Rest s q) (ins s) m) :
    Stable (Rest s q) (ins s) (pending Memory.write64 (ptr s) q m) :=
  writeRow e nz (writeRow e nz h 8 (by decide) 3073) 1672 (by decide) q.socket

end Libp2p.OnDial.ARM64
