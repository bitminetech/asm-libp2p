import Proofs.McPutX86_64Start
namespace Libp2p.McPut.X86_64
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
    (n : Nat) (h : n+8 ≤ 144) :
    read m (arg s+word n) = read s.mem (arg s+word n) := by
  exact st.read (fun _ g w => (e.separate _ w).2.1 (sub n h g))

theorem offsetKeep (e : Boundary r b s q) (st : Stable (owned s q) s.mem m) :
    read m (arg s) = word q.index := by
  have h := argKeep e st 0 (by decide)
  simp only [show word 0 = 0#64 from rfl,BitVec.add_zero] at h
  exact h.trans e.fields.offset

theorem dropCall (e : Boundary r b s q) (d : Live s t (b+29)) (mem : t.mem = saved s) (state : ptr t = ptr s) (input : arg t = arg s) :
    ∃ u, Part r b s q (dropPath) t u ∧ u.rip = b-112 ∧ u.ms = none ∧ u.regs.rsp = link s ∧ Kept s u ∧ u.mem = write (saved s) (link s) (b+38) ∧ ptr u = ptr s ∧ arg u = arg s+32 := by
  have regs := d.regs
  unfold Kept at regs
  have hh : Stable (Rest s q) (saved s) (saved s) := self _ _
  have ch := allChanges hh
  have im := loaded e ch
  have lw := e.linkW
  have ca : canonical (b+18446744073709551504#64) = true := by rw [show b+18446744073709551504#64 = b-112 by bv_omega]; exact e.cDrop
  simp [word,read,write,ptr,arg,link,BitVec.add_assoc] at im state input ca lw
  let path := dropPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      (roll t path).rip = b-112 ∧ (roll t path).ms = none ∧ (roll t path).regs.rsp = link s ∧ Kept s (roll t path) ∧ (roll t path).mem = write (saved s) (link s) (b+38) ∧ ptr (roll t path) = ptr s ∧ arg (roll t path) = arg s+32 := by
    simp [path,dropPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,link,word,regs,
      im,state,input,ca,lw,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,link,word]
    all_goals try bv_omega
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (dropPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)

theorem indexCall (e : Boundary r b s q) (d : Live s t (b+38)) (mem : t.mem = removed b s q)
    (h : Stable (Rest s q) (saved s) (removed b s q)) :
    ∃ u, Part r b s q (indexPath) t u ∧ u.rip = b-1936 ∧ u.ms = none ∧ u.regs.rsp = link s ∧ Kept s u ∧ u.mem = write (removed b s q) (link s) (b+59) ∧ ptr u = indexBase (ptr s) q ∧ arg u = arg s+8 := by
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
  have ca : canonical (b+18446744073709549680#64) = true := by rw [show b+18446744073709549680#64 = b-1936 by bv_omega]; exact e.cIndex

  simp [word,read,write,ptr,arg,link,BitVec.add_assoc] at im off ir in0 rr0 in1 rr1 ca lw
  let path := indexPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      (roll t path).rip = b-1936 ∧ (roll t path).ms = none ∧ (roll t path).regs.rsp = link s ∧ Kept s (roll t path) ∧ (roll t path).mem = write (removed b s q) (link s) (b+59) ∧ ptr (roll t path) = indexBase (ptr s) q ∧ arg (roll t path) = arg s+8 := by
    simp [path,indexPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,link,word,regs,
      im,off,ir,in0,rr0,in1,rr1,ca,lw,indexBase,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,link,word]
    all_goals try bv_omega
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (indexPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)


end Libp2p.McPut.X86_64
