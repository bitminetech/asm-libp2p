import Proofs.OnPartialSendX86_64Result
namespace Libp2p.OnPartialSend.X86_64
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



def writes (s : Cpu) (q : Request) (x : Word) :=
  Region (ptr s) q.key.extent x ∨ buffers s x ∨ nested s x

theorem childRange (e : Boundary r b s q) {f : Bool}
    (site : AtCall s u (b+29520) (b+264) (ptr s) (arg s+offset f) (passed b s q)) :
    ∀ x, GSSendPartial.X86_64.footprint u (packet q f) x → writes s q x := by
  rintro x ((h|h|h)|h)
  · exact .inr (.inr (.inl (by unfold GSSendPartial.X86_64.localBytes GSSendPartial.X86_64.frame at h; rw [site.sp] at h;exact h)))
  · change Region (ptr u) q.heap.extent x at h
    rw [site.state,e.valid.state] at h
    exact .inl h
  · change Region (arg u) 152 x at h
    rw [site.input] at h
    exact .inr (.inl (inBuffers s f h))
  · unfold GSSendPartial.X86_64.innerBytes GSSendPartial.X86_64.frame at h
    rw [site.sp] at h
    exact .inr (.inr (.inr h))

theorem launchRun (e : Boundary r b s q) (d : Live s t (b+241))
    (mem : t.mem = ready b s q) {f : Bool} (sel : selection q = some f)
    (input : arg t = arg s+offset f) :
    ∃ v, Chain r b s q t v (launch f) ∧ Done b s v q := by
  have src : arg t = descriptor (arg s) q := by rw [descriptor,descriptor_selected sel,input]
  obtain ⟨u,part,held,site,ev⟩ := sendCall e d mem src sel
  have entry := e.sendEntry f sel u site ev
  obtain ⟨v,run,abi,_,res,foot⟩ := GSSendPartial.X86_64.verified entry
  have fx : Stable (writes s q) (passed b s q) v.mem := by
    rw [← site.mem]
    exact weaken foot (childRange e site)
  have total := chain (passedSafe b s q)
    (weaken fx (fun x h => h.elim (fun z => .inl (.inr z)) (fun z => .inr z)))
  have matchesResult : Matches b s q v := by
    rw [Matches,reference,sel]
    exact ⟨u,site,ev,res,GSSendPartial.outcome (e.valid.packet f sel)⟩
  have live : Live s v (b+264) := by

    obtain ⟨regs,pc,sp,live⟩ := abi
    refine ⟨pc.trans site.ret,live,?_,?_⟩
    · rw [sp,site.sp,link]; bv_omega
    · unfold GSSendPartial.X86_64.Kept at regs
      unfold Held Kept at held
      simp [Kept,regs,held]
  obtain ⟨w,exit,done⟩ := close e live total matchesResult
  exact ⟨w,⟨u,part,v,⟨sel,site,ev,entry,run⟩,exit⟩,done⟩

end Libp2p.OnPartialSend.X86_64
