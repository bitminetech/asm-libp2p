import Proofs.QClosedX86_64Invoke0
import Models.QClosedX86_64Search
import Proofs.QClosedX86_64Blocks
import Proofs.QClosedX86_64Branch0
import Proofs.QConnOfX86_64Equal

namespace Libp2p.QClosed.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem carry {before : States c.a} (h : before (project c.a m)) (w : Untouched c.a m n) :
    before (project c.a n) := by
  have eq : project c.a n = project c.a m := funext fun x => w x.val x.property
  rw [eq]
  exact h

theorem invokeSearch (e : Boundary rights c s) (env : SearchEnvironment c s)
    (h : Held c s t) (site : SearchSite c t) (prev : Untouched c.a (view s.mem) (view t.mem)) :
    ∃ u, SearchRun c t u ∧ At c s u (c.base+29) ∧
      Untouched c.a (view s.mem) (view u.mem) ∧ (view u.mem).read64 (c.frame+48) = word (offset c.a.q) := by
  have en := env t h.frame h.live site (funext fun x => (prev x.val x.property).symm)

  obtain ⟨u,run,_,pc,sp,status,mem,env',_,reg⟩ := QConnOf.X86_64.executes _ _ _ en
  have keep : kept u = kept s := by
    apply Eq.trans _ h.keep
    simp only [VarintLength.X86_64.ambient,Prod.mk.injEq] at env'
    simp only [kept,ScoreMeshLeave.X86_64.saved,Prod.mk.injEq]
    exact ⟨⟨reg .rbx (by simp),reg .rbp (by simp),reg .r12 (by simp),reg .r13 (by simp),
      reg .r14 (by simp),reg .r15 (by simp),env'.1,env'.2.1,by rw [env'.2.2.1],env'.2.2.2.2⟩,
      by rw [env'.2.2.2.1]⟩
  have top : u.regs.rsp = c.frame := by rw [sp,site.stack]; simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have post : u.mem = poke t.mem (c.frame+48) (word (offset c.a.q)) := by
    rw [mem,QConnOf.X86_64.referenceMemory,show QConnOf.X86_64.resultAddr t = c.frame+48 from site.output]
    rfl
  have frame : Same c s u.mem := by rw [post]; exact Same.writeAt e h.frame (.inl ⟨48,by decide,by decide,by decide,rfl⟩) _
  have unchanged : Untouched c.a (view t.mem) (view u.mem) := by
    rw [post]; exact localUntouched e _ ⟨48,by decide,by decide,by decide,rfl⟩ _
  have write : (view u.mem) = (view t.mem).write64 (c.frame+48) (word (offset c.a.q)) := by rw [post];exact writeView _ _ _
  refine ⟨u,⟨en,site,run⟩,⟨⟨status,frame,keep,?_⟩,pc.trans site.link,top⟩,prev.trans unchanged,?_⟩
  · rw [write]
    exact h.saved.scratch e 48 (by decide) (by decide) (by decide) _
  · rw [write,savedHere]


end Libp2p.QClosed.X86_64
