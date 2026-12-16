import Proofs.StreamNewX86_64Connect
namespace Libp2p.StreamNew.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 7500000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)

theorem backLink (e : Boundary r b s q) (d : Live s t (b+294))
    (mem : t.mem = m) (st : Stable (Rest s q) (saved s) m) (prev : q.head ≠ -1)
    (x : t.regs.rdi = ptr s)
    (z : t.regs.rax = index q)
    (v : t.regs.rcx = q.head+1)
    (f : t.regs.rsi = word q.streams.offset) :
    ∃ u, Part r b s q (backPath) t u ∧ Live s u (b+319) ∧ u.mem = write m (ptr s+previous q+120) (index q) ∧
      Stable (Rest s q) (saved s) (write m (ptr s+previous q+120) (index q)) := by
  have regs := d.regs
  unfold Kept at regs
  have im := loaded e (allChanges st)
  have hi : (previous q).toNat+120+8 ≤ q.extent := by have := previousRange e.valid prev; omega
  have loc : ptr s + word ((previous q).toNat+120) = ptr s+previous q+120 := by
    simp [word,BitVec.ofNat_add,BitVec.add_assoc]
  have g := (e.stateRights _ hi).2
  rw [loc] at g
  have grant := g
  have final : Stable (Rest s q) (saved s) (write m (ptr s+previous q+120) (index q)) := by
    rw [← loc]
    exact st.word (fun _ j => .inr (.inr (.inl (sub _ hi j))))
  have reverse : (q.head+1#64-1#64)*368#64+(word q.streams.offset+(ptr s+120#64)) = ptr s+(word q.streams.offset+(q.head*368#64+120#64)) := by bv_omega
  simp [previous,word,read,write,ptr,arg,out,link,BitVec.add_assoc] at x z v f im grant final reverse
  let path := backPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (b+319) ∧ (roll t path).mem = write m (ptr s+previous q+120) (index q) ∧
      Stable (Rest s q) (saved s) (write m (ptr s+previous q+120) (index q)) := by
    simp [path,backPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      x,z,v,f,im,grant,final,reverse,previous,ShellSize.X86_64.multiplied,Slot.X86_64.advanced,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (backPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)


end Libp2p.StreamNew.X86_64
