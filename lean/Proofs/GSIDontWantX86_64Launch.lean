import Proofs.GSIDontWantX86_64Reload
namespace Libp2p.GSIDontWant.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)


variable {cur cell count : Word} {x : Entry} {n : Nat}
theorem sendCall (e : Boundary r b s q) (d : Live s t (b+142)) (mem : t.mem = m)
     (st : Stable (Rest s q) (saved s) m) (p : ptr t = ptr s) (src : arg t = arg s) (num : t.regs.rdx = word n) (ix : t.regs.rcx = cur) (loc : t.regs.r8 = cell) :
    ∃ u, Part r b s cur cell sendPath t u ∧ Held s u ∧ AtCall s u (b-73680) (b+170) (ptr s) (arg s+48) (passed b s cur n cell m) := by
  obtain ⟨u,part,h,memory,state,input⟩ := sendArgs e d mem st p src num ix loc
  have back : ret u = b+170 := by
    rw [ret,memory,h.2.2.1]
    exact stored (prepared s cur n cell m) (link s) (b+170)
  have ctr : u.mxcsr = s.mxcsr := h.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨u,part,h.2.2.2,⟨h.1,h.2.1,h.2.2.1,back,state,input,memory,ctr⟩⟩

theorem childRange (span : x.packet.heap.extent = q.size) (site : AtCall s u (b-73680) (b+170) (ptr s) (arg s+48) (passed b s cur n cell m)) :
    ∀ v, GSSendIds.X86_64.footprint u x.packet v → edits s q v := by
  rintro v ((h|h|h)|h)
  · unfold GSSendIds.X86_64.localBytes GSSendIds.X86_64.frame at h
    rw [site.sp] at h
    exact .inr (.inr (.inr (.inl h)))
  · change Region (ptr u) x.packet.heap.extent v at h
    rw [site.state,span] at h
    exact .inl h
  · change Region (arg u) 196712 v at h
    rw [site.input] at h
    exact .inr (.inl h)
  · unfold GSSendIds.X86_64.innerBytes GSSendIds.X86_64.frame at h
    rw [site.sp] at h
    exact .inr (.inr (.inr (.inr h)))

theorem submitted (_held : Held s u) (site : AtCall s u (b-73680) (b+170) (ptr s) (arg s+48) (passed b s cur n cell m)) (x : Entry) :
    GSSendIds.X86_64.result (b-73680) u x.packet = submit b s cur n cell x m := by
  have p := site.state
  have src := site.input
  unfold ptr at p
  unfold arg at src
  simp [submit,GSSendIds.reference,GSSendIds.X86_64.result,GSSendIds.X86_64.reserve,GSSendIds.X86_64.publish,
    GSSendIds.X86_64.spills,GSSendIds.X86_64.eventPtr,GSSendIds.X86_64.frame,
    GSSendIds.X86_64.slot,ptr,arg,Cpu.setReg,Regs.set,Value.writeView,site.mem,site.sp,p,src]

theorem sendOne (e : Boundary r b s q) (d : Live s t (b+142)) (mem : t.mem = m)
     (st : Stable (Rest s q) (saved s) m) (p : ptr t = ptr s) (src : arg t = arg s) (num : t.regs.rdx = word n) (ix : t.regs.rcx = cur) (loc : t.regs.r8 = cell) (h : RowAt r b s q cur cell x n m) (span : x.packet.heap.extent = q.size) (yes : eligible q cur x) :
    ∃ u, Chain r b s t u (delivery q cur cell x) ∧ Live s u (b+194) ∧
      Stable (Rest s q) (saved s) u.mem ∧ u.mem = submit b s cur n cell x m ∧ ptr u = ptr s ∧ arg u = arg s ∧ u.regs.rdx = word n ∧ u.regs.rcx = cur ∧ u.regs.r8 = cell := by
  obtain ⟨u,part,held,site⟩ := sendCall e d mem st p src num ix loc
  have entry := h.invoke yes u site
  obtain ⟨v,run,abi,_,res,foot⟩ := GSSendIds.X86_64.verified entry
  have fx : Stable (edits s q) (passed b s cur n cell m) v.mem := by
    rw [← site.mem]
    exact weaken foot (childRange span site)
  have total := chain (submittedSafe b cur n cell st) (weaken fx (fun _ h => .inr h))
  have safe := chain (savedAfter s q cur n cell m) fx
  have live : Live s v (b+170) := by
    obtain ⟨regs,pc,sp,live⟩ := abi
    refine ⟨pc.trans site.ret,live,?_,?_⟩
    · rw [sp,site.sp,link]; bv_omega
    · unfold GSSendIds.X86_64.Kept at regs
      unfold Held Kept at held
      simp [Kept,regs,held]
  obtain ⟨w,last,hw,wm,regs⟩ := reload e live rfl total safe
  rw [delivery,if_pos yes]
  exact ⟨w,⟨u,part,v,⟨site.state,site.input,site.sp,entry,run⟩,w,last,rfl⟩,hw,wm.symm ▸ total,
    wm.trans (res.trans (submitted held site x)),regs⟩

end Libp2p.GSIDontWant.X86_64
