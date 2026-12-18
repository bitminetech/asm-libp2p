import Proofs.OnStreamCloseX86_64Ready
import Proofs.PeerEvictX86_64Setup
import Proofs.YamuxEmitX86_64Words
namespace Libp2p.YamuxEmit.X86_64
open X86 hiding Region
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)


set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false
open PeerEvict.X86_64 (Stable readStored)
open StreamQueue.X86_64 (weaken self)

variable {r : Rights} {b : Word} {s t u : Cpu} {q : Request} {initial : Cursor}
  {m n : Mem} {rs : List Record} {z : Spot} {P : Word → Prop}

theorem step_dataFull (e : Boundary r b s q initial) (c : Cursor) (h : Chunk) (xs : List Chunk) :
    Progress r b s q initial ⟨.dataFull h xs,c⟩ := by
  intro rs path ok t inv
  obtain ⟨st,agree,control⟩ := inv
  obtain ⟨pc,sp,live,⟨k1,k2,k3,k4,k5⟩,⟨conn,stream,pos,limit,addr,state,flags,wire,start,ext⟩,ans⟩ := control
  have changeAll := allChanges st
  have im := loaded e changeAll
  have canon := e.branches 962 (by decide)
  have queue : c.queue = h::xs := ok.1
  have testOk : c.credit ≠ 0 ∧ c.room q < 13 := ok.2
  try simp [needsClose,bit] at testOk
  obtain ⟨ok1,ok2⟩ := testOk
  have valid : Ready q c := e.valid _ _ path
  have md : Metadata (read t.mem) (buffers s) q c := fields e path True.intro agree
  have headAt := md.head
  have perm88 := (e.stateRights _ (streamField valid 88 (by decide) (by decide)).2).1
  have creditAt := md.credit
  have perm64 := (e.stateRights _ (streamField valid 64 (by decide) (by decide)).2).1
  have headEq : c.head ≠ -1 := (headFacts valid queue).1.symm ▸ (headFacts valid queue).2.1
  have difference : dst s+q.skip+q.capacity - (dst s+c.pos q) = c.room q := by unfold Cursor.pos Cursor.room; bv_omega
  simp [BitVec.lt_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,read,write,ret,link] at conn stream pos limit addr state flags wire start pc sp live k1 k2 k3 k4 k5 im canon ok1 ok2 headAt perm88 creditAt perm64 headEq difference
  let y := roll t (code q ⟨.dataFull h xs,c⟩)
  have test : Located b t (code q ⟨.dataFull h xs,c⟩) ∧
      trace t (code q ⟨.dataFull h xs,c⟩) = traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q ⟨.dataFull h xs,c⟩ ∧
      (∀ o ∈ traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q ⟨.dataFull h xs,c⟩, permits r o) ∧
      y.mem = t.mem ∧
      Control b s q (Edge.dst q ⟨.dataFull h xs,c⟩) y := by
    simp [y,code,event,traceAt,trace,Located,roll,Control,registers,kept,
      word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,read,write,ret,link,
      effect,effectWith,again,load,store,callEffect,permits,offsets,Cpu.setReg,Regs.set,Regs.get,
      Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,
      OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.eqFlag,
      OnStreamClose.X86_64.neFlag,ShellSize.X86_64.trunc_quad,Handle.X86_64.shift,Slot.X86_64.advanced,
      OnStreamClose.X86_64.zero,Cpu.push,Cpu.writeMem,Cpu.getXmm,instructions,sites,mask80,ne80,trunc80,d80,
      conn,stream,pos,limit,addr,state,flags,wire,start,pc,sp,live,k1,k2,k3,k4,k5,im,canon,ok1,ok2,headAt,perm88,creditAt,perm64,headEq,difference]
  obtain ⟨loc,tr,perm,mem,ctrl⟩ := test
  have run : Segment r b t (traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q ⟨.dataFull h xs,c⟩) y := by
    rw [← tr]
    exact loc.run e.code (tr.symm ▸ perm)
  refine ⟨y,⟨y,run,rfl⟩,?_,?_,ctrl⟩
  · rw [mem]; exact st
  · rw [mem,modelMove s q _ _ ok rfl]; exact agree

end Libp2p.YamuxEmit.X86_64
