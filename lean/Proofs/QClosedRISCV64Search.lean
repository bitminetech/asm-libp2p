import Proofs.QClosedRISCV64Invoke0
import Models.QClosedRISCV64Search
import Proofs.QClosedRISCV64Blocks
import Proofs.QClosedRISCV64Branch0
import Proofs.QConnOfRISCV64Equal
noncomputable section

namespace Libp2p.QClosed.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem resolveUnique {a : QConnOf.RISCV64.Call} (en : QConnOf.RISCV64.Entry a p s) (l : QConnOf.RISCV64.Run a s t) (r : QConnOf.RISCV64.Run a s u) : t = u := by
  obtain ⟨_,_,_,det⟩ := QConnOf.RISCV64.equal.termination _ _ _ en
  exact (det _ _ l).1.trans (det _ _ r).1.symm

theorem carry {before : States c.a} (h : before (project c.a m)) (w : Untouched c.a m n) :
    before (project c.a n) := by
  have eq : project c.a n = project c.a m := funext fun x => w x.val x.property
  rw [eq]
  exact h

theorem invokeSearch (e : Boundary c p s) (env : SearchEnvironment c p s)
    (h : Held c p s t) (site : SearchSite c t) (prev : Untouched c.a (view p s) (view p t)) :
    ∃ u, SearchRun c p t u ∧ At c p s u (c.base+28) ∧
      Untouched c.a (view p s) (view p u) ∧ (view p u).read64 (c.frame+48) = word (offset c.a.q) := by
  have en := env t h.stable h.frame site (funext fun x => (prev x.val x.property).symm)
  obtain ⟨u,run,pc,regs⟩ := QConnOf.RISCV64.equal.abi _ _ _ en
  obtain ⟨v,rv,tags,effects,cycles,choices⟩ := QConnOf.RISCV64.equal.effects _ _ _ en
  cases resolveUnique en run rv
  obtain ⟨w,rw',mem,ram,_,away⟩ := QConnOf.RISCV64.equal.memorySafety _ _ _ en
  cases resolveUnique en run rw'
  have pass : Stable p t u := by
    refine ⟨fun r hr _ _ => regs r (by cases r <;> first | rfl | contradiction),tags,effects,cycles,choices,ram,?_⟩
    rw [regs .fcsr rfl,regs .mstatus rfl]
    exact .same _ _
  have post : u.mem = (storeWord p t (c.frame+48) (word (offset c.a.q))).mem := mem
  have frame : Same c p s u := by
    intro y map no
    rw [post]
    exact Same.store e h.frame (.inl ⟨48,by decide,by decide,by decide,rfl⟩) _ _ map no
  have write : (view p u) = (view p t).write64 (c.frame+48) (word (offset c.a.q)) :=
    (viewEq (p:=p) post).trans (writeView e t _ _)
  have unchanged : Untouched c.a (view p t) (view p u) := by
    rw [write]; exact localUntouched e _ ⟨48,by decide,by decide,by decide,rfl⟩ _
  refine ⟨u,⟨en,site,run⟩,⟨⟨chainStable h.stable pass,frame,?_⟩,pc,(regs .x2 rfl).trans site.stack⟩,prev.trans unchanged,?_⟩
  · rw [write]
    exact h.saved.scratch e 48 (by decide) (by decide) (by decide) _
  · rw [write,savedHere]


end Libp2p.QClosed.RISCV64
