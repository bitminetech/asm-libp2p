import Proofs.StreamFreeX86_64Start
namespace Libp2p.StreamFree.X86_64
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
    (n : Nat) (h : n+8 ≤ 160) :
    read m (arg s+word n) = read s.mem (arg s+word n) := by
  exact st.read (fun _ g w => (e.separate _ w).2.1 (sub n h g))

theorem rpcCall (e : Boundary r b s q) (d : Live s t (b+18)) (mem : t.mem = queued b s q)
    (h : Stable (Rest s q) (saved s) (queued b s q)) :
    ∃ u, Part r b s q (rpcPath) t u ∧ u.rip = b-110304 ∧ u.ms = none ∧ u.regs.rsp = link s ∧ Kept s u ∧ u.mem = write (queued b s q) (link s) (b+36) ∧ ptr u = ptr s ∧ arg u = arg s+8 := by
  have regs := d.regs
  unfold Kept at regs
  have ch := allChanges h
  have im := loaded e ch
  have in0 := keep0 e h
  have rr0 := (e.stack 0 (by decide)).1
  have in1 := keep8 e h
  have rr1 := (e.stack 8 (by decide)).1
  have lw := e.linkW
  have ca : canonical (b+18446744073709441312#64) = true := by rw [show b+18446744073709441312#64 = b-110304 by bv_omega]; exact e.cFree

  simp [word,read,write,ptr,arg,link,BitVec.add_assoc] at im in0 rr0 in1 rr1 ca lw
  let path := rpcPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      (roll t path).rip = b-110304 ∧ (roll t path).ms = none ∧ (roll t path).regs.rsp = link s ∧ Kept s (roll t path) ∧ (roll t path).mem = write (queued b s q) (link s) (b+36) ∧ ptr (roll t path) = ptr s ∧ arg (roll t path) = arg s+8 := by
    simp [path,rpcPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,link,word,regs,
      im,in0,rr0,in1,rr1,ca,lw,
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
  rw [← show trace t (rpcPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)


theorem propsCall (e : Boundary r b s q) (d : Live s t (b+36)) (mem : t.mem = freed b s q)
    (h : Stable (Rest s q) (saved s) (freed b s q)) :
    ∃ u, Part r b s q (propsPath) t u ∧ u.rip = b-110304 ∧ u.ms = none ∧ u.regs.rsp = link s ∧ Kept s u ∧ u.mem = write (freed b s q) (link s) (b+54) ∧ ptr u = ptr s ∧ arg u = arg s+16 := by
  have regs := d.regs
  unfold Kept at regs
  have ch := allChanges h
  have im := loaded e ch
  have in0 := keep0 e h
  have rr0 := (e.stack 0 (by decide)).1
  have in1 := keep8 e h
  have rr1 := (e.stack 8 (by decide)).1
  have lw := e.linkW
  have ca : canonical (b+18446744073709441312#64) = true := by rw [show b+18446744073709441312#64 = b-110304 by bv_omega]; exact e.cFree

  simp [word,read,write,ptr,arg,link,BitVec.add_assoc] at im in0 rr0 in1 rr1 ca lw
  let path := propsPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      (roll t path).rip = b-110304 ∧ (roll t path).ms = none ∧ (roll t path).regs.rsp = link s ∧ Kept s (roll t path) ∧ (roll t path).mem = write (freed b s q) (link s) (b+54) ∧ ptr (roll t path) = ptr s ∧ arg (roll t path) = arg s+16 := by
    simp [path,propsPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,link,word,regs,
      im,in0,rr0,in1,rr1,ca,lw,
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
  rw [← show trace t (propsPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)



end Libp2p.StreamFree.X86_64
