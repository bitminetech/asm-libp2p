import Proofs.StreamNewX86_64Reads
namespace Libp2p.StreamNew.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)

theorem start (e : Boundary r b s q) : Part r b s q startPath s (probe b s q) := by
  have i1 := localImage e (low s)
  have i2 := localImage e (two s)
  have i3 := localImage e (savedAll s)
  have w0 := (e.stack 0 (by decide)).2
  have w1 := (e.stack 8 (by decide)).2
  have w2 := (e.stack 16 (by decide)).2
  have w3 := e.linkW
  have i4 := localImage e (pre1 s q)
  have i5 := localImage e (pre2 s q)
  have i6 := localImage e (pre3 s q)
  have w4 := (e.stack 24 (by decide)).2
  have w5 := (e.stack 32 (by decide)).2
  have w6 := (e.stack 40 (by decide)).2
  obtain ⟨lo,hi⟩ := ownerRange e.valid
  have countMask := mask e.valid
  have startEq : q.table.offset = q.streams.offset := rfl
  have counted := (readFixed e ((conn q).toNat+1528) (by omega) (savedAll s))
  have rights := (e.stateRights ((conn q).toNat+1528) (fixed e.valid (by omega))).1
  have caEq : ptr s+word ((conn q).toNat+1528) = ptr s+conn q+1528 := by
    simp [word,BitVec.ofNat_add,BitVec.add_assoc]
  rw [caEq] at counted rights
  have live := counted.trans e.fields.live
  have owner : read (saved s) (arg s) = conn q := by
    refine Eq.trans ((savedAll s).read ?_) e.fields.connection
    rintro _ ⟨j,hj,rfl⟩ d
    exact (e.separate _ (.inl (.inl d))).2.1 ⟨j,by omega,rfl⟩
  have ra := e.flagsR
  have r1 := (e.stateRights 1312 (fixed e.valid (by omega))).1
  have r2 := (e.stateRights 1320 (fixed e.valid (by omega))).1
  have f1 := (readFixed e 1312 (by omega) (savedAll s)).trans e.fields.start
  have f2 := (readFixed e 1320 (by omega) (pre1 s q)).trans e.fields.count
  have ca := e.cAlloc
  simp [BitVec.sub_eq_add_neg] at ca
  simp [startEq,BitVec.add_assoc,link,prepared,fields,read,saved,pair,ptr,arg,out,write,frame,word] at i1 i2 i3 i4 i5 i6 w0 w1 w2 w3 w4 w5 w6 r1 r2 f1 f2 rights ra live owner countMask
  have test : Located b s startPath ∧
      trace s startPath = startPath.map (event b s q) ∧
      (∀ o ∈ startPath.map (event b s q), permits r o) ∧
      roll s startPath = probe b s q := by
    simp [startPath,probe,prepared,fields,word,pair,saved,frame,link,ptr,arg,out,i1,i2,i3,w0,w1,w2,w3,i4,i5,i6,w4,w5,w6,r1,r2,f1,f2,ca,show conn q + (s.regs.rdi+1528#64) = s.regs.rdi+(conn q+1528#64) by bv_omega,rights,ra,live,owner,countMask,startEq,Handle.X86_64.shift,Slot.X86_64.advanced,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad]
    all_goals try simp [BitVec.sub_eq_add_neg,ca]
  obtain ⟨loc,tr,ok,eq⟩ := test
  unfold Part
  rw [← tr,← eq]
  exact loc.run e.code (tr.symm ▸ ok)

structure Live (s t : Cpu) (atPC : Word) : Prop where
  pc : t.rip = atPC
  running : t.ms = none
  sp : t.regs.rsp = frame s
  regs : Kept s t


theorem slotPC {w : AllocSlot.X86_64.Rights} {stop : Word} {es : List Observation}
    (h : AllocSlot.X86_64.FirstReturn w b stop s es t) : t.rip = stop := by
  induction h with
  | done _ ret => exact ret
  | next _ _ _ _ _ _ _ ih => exact ih

theorem lookup (e : Boundary r b s q) :
    ∃ x, AllocSlot.X86_64.Run (slotRights r) (b-31840) (probe b s q) x q.table ∧
      Live s x (b+88) ∧ x.mem = checked b s q := by
  obtain ⟨x,run,_,_,ms,sp,⟨a,c,d,f,g,h,_,k⟩,_,mem⟩ := AllocSlot.X86_64.call e.slotEntry
  exact ⟨x,run,⟨(slotPC run).trans (stored (prepared s q) (link s) (b+88)),ms,
    sp.trans (BitVec.sub_add_cancel _ _),⟨a,c,d,f,g,h,k⟩⟩,mem⟩

end Libp2p.StreamNew.X86_64
