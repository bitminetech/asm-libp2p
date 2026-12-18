import Proofs.GSIDontWantARM64ReadSender
import Proofs.GSIDontWantARM64ReadTag
import Proofs.GSIDontWantARM64ReadFlags
import Proofs.GSIDontWantARM64ReadStream
import Proofs.GSIDontWantARM64ReadMember
import Proofs.GSIDontWantARM64ReadPartial
import Proofs.GSIDontWantARM64ReadTest
namespace Libp2p.GSIDontWant.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)

variable {cur cell count : Word} {x : Entry} {n : Nat}
theorem advance (e : CallBoundary b s q) (d : Live s t (b+196)) (mem : t.mem = m) (st : Stable (Rest s q) (saved s) m) (p : ptr t = ptr s) (src : arg t = arg s) (num : t.readReg64 .x2 = count) (ix : t.readReg64 .x3 = cur) (loc : t.readReg64 .x4 = cell) :
    ∃ u, Part b s cur cell (advancePath) t u ∧ Live s u (b+44) ∧ u.mem = m ∧ ptr u = ptr s ∧ arg u = arg s ∧ u.readReg64 .x2 = count-1 ∧ u.readReg64 .x3 = cur+184 ∧ u.readReg64 .x4 = cell+q.stride := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have im := loaded e (allChanges st)
  have gr := (allChanges st).2.1 _ _ (e.strideR)
  have val : Memory.read64 m (arg s+24) = q.stride := (headerRead e st 24 (by decide)).trans e.fields.2.2.2.2.2.2.1

  simp [State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a im p src num ix loc val gr
  let path := advancePath
  have loc : Located b t path ∧ trace b t path = path.map (event b s cur cell) ∧
      (roll b t path).pc = (b+44) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = m ∧ ptr (roll b t path) = ptr s ∧ arg (roll b t path) = arg s ∧ (roll b t path).readReg64 .x2 = count-1 ∧ (roll b t path).readReg64 .x3 = cur+184 ∧ (roll b t path).readReg64 .x4 = cell+q.stride := by
    simp [path,advancePath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,p,src,num,ix,loc,val,gr]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (advancePath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    simp [ambient,path,advancePath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,p,src,num,ix,loc,val,gr]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),
      path,advancePath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,p,src,num,ix,loc,val,gr]

theorem prepend {ks : List Block} {k : Block} {P : State → Prop}
    (h : Piece b s t u k) (g : ∃ w, Chain b s u w ks ∧ P w) :
    ∃ w, Chain b s t w (k::ks) ∧ P w := by
  obtain ⟨w,tail,res⟩ := g
  exact ⟨w,⟨u,h,tail⟩,res⟩

theorem selectPeer (e : CallBoundary b s q) (d : Live s t (b+48)) (mem : t.mem = m)
     (st : Stable (Rest s q) (saved s) m) (p : ptr t = ptr s) (src : arg t = arg s) (num : t.readReg64 .x2 = count) (ix : t.readReg64 .x3 = cur) (loc : t.readReg64 .x4 = cell) (h : RowAt b s q cur cell x n m) :
    ∃ u, Chain b s t u (gates q cur cell x) ∧
      Live s u (if eligible q cur x then b+152 else b+196) ∧ u.mem = m ∧ ptr u = ptr s ∧ arg u = arg s ∧ u.readReg64 .x2 = count ∧ u.readReg64 .x3 = cur ∧ u.readReg64 .x4 = cell := by
  unfold gates eligible
  obtain ⟨u,run,d,mem,p,src,num,ix,loc⟩ := readSender e d mem st p src num ix loc
  by_cases h0 : cur = q.sender
  case pos =>
    simp only [ne_eq,show (cur = q.sender) = True from propext (iff_true_intro h0),if_true,if_false,not_true_eq_false,not_false_eq_true,true_and,false_and] at d ⊢
    exact ⟨u,⟨u,run,rfl⟩,d,mem,p,src,num,ix,loc⟩
  simp only [ne_eq,show (cur = q.sender) = False from propext (iff_false_intro h0),if_true,if_false,not_true_eq_false,not_false_eq_true,true_and,false_and] at d ⊢
  refine prepend run ?_
  obtain ⟨u,run,d,mem,p,src,num,ix,loc,addr⟩ := readTag e d mem st p src num ix loc h
  by_cases h1 : tag x = 1
  case neg =>
    simp only [ne_eq,show (tag x = 1) = False from propext (iff_false_intro h1),if_true,if_false,not_true_eq_false,not_false_eq_true,true_and,false_and] at d ⊢
    exact ⟨u,⟨u,run,rfl⟩,d,mem,p,src,num,ix,loc⟩
  simp only [ne_eq,show (tag x = 1) = True from propext (iff_true_intro h1),if_true,if_false,not_true_eq_false,not_false_eq_true,true_and,false_and] at d ⊢
  refine prepend run ?_
  obtain ⟨u,run,d,mem,p,src,num,ix,loc,addr,fl⟩ := readFlags e d mem st p src num ix loc h addr
  by_cases h2 : caps x = 10
  case neg =>
    simp only [ne_eq,show (caps x = 10) = False from propext (iff_false_intro h2),if_true,if_false,not_true_eq_false,not_false_eq_true,true_and,false_and] at d ⊢
    exact ⟨u,⟨u,run,rfl⟩,d,mem,p,src,num,ix,loc⟩
  simp only [ne_eq,show (caps x = 10) = True from propext (iff_true_intro h2),if_true,if_false,not_true_eq_false,not_false_eq_true,true_and,false_and] at d ⊢
  refine prepend run ?_
  obtain ⟨u,run,d,mem,p,src,num,ix,loc,fl⟩ := readStream e d mem st p src num ix loc h addr fl
  by_cases h3 : x.packet.push.outbound = -1
  case pos =>
    simp only [ne_eq,show (x.packet.push.outbound = -1) = True from propext (iff_true_intro h3),if_true,if_false,not_true_eq_false,not_false_eq_true,true_and,false_and] at d ⊢
    exact ⟨u,⟨u,run,rfl⟩,d,mem,p,src,num,ix,loc⟩
  simp only [ne_eq,show (x.packet.push.outbound = -1) = False from propext (iff_false_intro h3),if_true,if_false,not_true_eq_false,not_false_eq_true,true_and,false_and] at d ⊢
  refine prepend run ?_
  obtain ⟨u,run,d,mem,p,src,num,ix,loc,fl,subscribed⟩ := readMember e d mem st p src num ix loc h fl
  by_cases h4 : GSIDontWant.sub x = 3
  case neg =>
    simp only [ne_eq,show (GSIDontWant.sub x = 3) = False from propext (iff_false_intro h4),if_true,if_false,not_true_eq_false,not_false_eq_true,true_and,false_and] at d ⊢
    exact ⟨u,⟨u,run,rfl⟩,d,mem,p,src,num,ix,loc⟩
  simp only [ne_eq,show (GSIDontWant.sub x = 3) = True from propext (iff_true_intro h4),if_true,if_false,not_true_eq_false,not_false_eq_true,true_and,false_and] at d ⊢
  refine prepend run ?_
  obtain ⟨u,run,d,mem,p,src,num,ix,loc⟩ := readPartial e d mem st p src num ix loc fl subscribed
  exact ⟨u,⟨u,run,rfl⟩,d,mem,p,src,num,ix,loc⟩

end Libp2p.GSIDontWant.ARM64
