import Proofs.SeenAddX86_64Start
namespace Libp2p.SeenAdd.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)

theorem argKeep (e : Boundary r b s q) (st : Stable (owned s q) s.mem m)
    (n : Nat) (h : n+8 ≤ 120) :
    read m (arg s+word n) = read s.mem (arg s+word n) := by
  exact st.read (fun _ g w => (e.separate _ w).2.1 (sub n h g))

theorem offsetKeep (e : Boundary r b s q) (st : Stable (owned s q) s.mem m) :
    read m (arg s) = word q.index := by
  have h := argKeep e st 0 (by decide)
  simp only [show word 0 = 0#64 from rfl,BitVec.add_zero] at h
  exact h.trans e.fields.offset

theorem dropCall (e : Boundary r b s q) (d : Live s t (b+34)) (mem : t.mem = ins s) (state : ptr t = ptr s) (input : arg t = arg s) :
    ∃ u, Part r b s q (dropPath) t u ∧ u.rip = b+49360 ∧ u.ms = none ∧ u.regs.rsp = link s ∧ Kept s u ∧ u.mem = write (ins s) (link s) (b+63) ∧ ptr u = indexBase (ptr s) q ∧ arg u = arg s+32 ∧ out u = table (ptr s) q ∧ u.regs.rcx = ptr s+1536 := by
  have regs := d.regs
  unfold Kept at regs
  have hh : Stable (Rest s q) (ins s) (ins s) := self _ _
  have ch := allChanges hh
  have im := loaded e ch
  have off := offsetKeep e ch
  have ir := e.inputR 0 (by decide)
  have tb : read (ins s) (ptr s+1368) = word q.entries := by
    refine Eq.trans ((insAll s).read ?_) e.fields.table
    exact fun _ g h => e.stackApart _ (.inl h) (sub 1368 (by have := e.valid.header;omega) g)
  have wr := (e.stateRights 1368 (by have := e.valid.header;omega)).1
  have comm : word q.entries + ptr s = ptr s + word q.entries := BitVec.add_comm ..
  have lw := e.linkW
  have ca : canonical (b+49360#64) = true := e.cDrop

  simp [word,read,write,ptr,arg,out,link,BitVec.add_assoc] at im off ir state input tb wr comm ca lw
  let path := dropPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      (roll t path).rip = b+49360 ∧ (roll t path).ms = none ∧ (roll t path).regs.rsp = link s ∧ Kept s (roll t path) ∧ (roll t path).mem = write (ins s) (link s) (b+63) ∧ ptr (roll t path) = indexBase (ptr s) q ∧ arg (roll t path) = arg s+32 ∧ out (roll t path) = table (ptr s) q ∧ (roll t path).regs.rcx = ptr s+1536 := by
    simp [path,dropPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      im,off,ir,state,input,tb,wr,comm,ca,lw,indexBase,table,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (dropPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)

theorem indexCall (e : Boundary r b s q) (d : Live s t (b+63)) (mem : t.mem = removed b s q)
    (h : Stable (Rest s q) (ins s) (removed b s q)) :
    ∃ u, Part r b s q (indexPath) t u ∧ u.rip = b-624 ∧ u.ms = none ∧ u.regs.rsp = link s ∧ Kept s u ∧ u.mem = write (removed b s q) (link s) (b+84) ∧ ptr u = indexBase (ptr s) q ∧ arg u = arg s+8 := by
  have regs := d.regs
  unfold Kept at regs
  have ch := allChanges h
  have im := loaded e ch
  have off := offsetKeep e ch
  have ir := e.inputR 0 (by decide)
  have in0 := keep0 e h
  have rr0 := (e.stack 0 (by decide)).1
  have in1 := keep8 e h
  have rr1 := (e.stack 8 (by decide)).1
  have lw := e.linkW
  have ca : canonical (b+18446744073709550992#64) = true := by rw [show b+18446744073709550992#64 = b-624 by bv_omega]; exact e.cIndex

  simp [word,read,write,ptr,arg,out,link,BitVec.add_assoc] at im off ir in0 rr0 in1 rr1 ca lw
  let path := indexPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      (roll t path).rip = b-624 ∧ (roll t path).ms = none ∧ (roll t path).regs.rsp = link s ∧ Kept s (roll t path) ∧ (roll t path).mem = write (removed b s q) (link s) (b+84) ∧ ptr (roll t path) = indexBase (ptr s) q ∧ arg (roll t path) = arg s+8 := by
    simp [path,indexPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      im,off,ir,in0,rr0,in1,rr1,ca,lw,indexBase,table,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word]
    all_goals try bv_omega
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (indexPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)


end Libp2p.SeenAdd.X86_64
