import Proofs.OnOpenStreamX86_64PathReport
import Proofs.OnOpenStreamX86_64Finish
import Proofs.HeapAllocX86_64Memory
import Proofs.OnOpenStreamX86_64Notify
namespace Libp2p.OnOpenStream.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)

def Done (b : Word) (s t : Cpu) (q : Request) :=
  Preserved s t ∧ t.regs.rax = 0 ∧ Matches b s t q ∧ Footprint s t q

theorem failCall (e : Boundary r b s q) (d : Live s t (b+350)) (mem : t.mem = m)
    (st : Stable (Rest s q) (spilled s) m) (bad : failed q) (pending : Pending b s q m)
    (why : Word) (reason : read m (frame s+56) = why) :
    ∃ z, Chain r b s q t z (failureRoute q) ∧ Preserved s z ∧ z.regs.rax = 0 ∧
      z.mem = report b s q m why ∧ Footprint s z q := by
  obtain ⟨u,w,v,pre,call,check,atBranch,after,offset⟩ := notifyCall e d mem st bad pending
  have fixed := reservedSafe e st
  unfold failureRoute
  by_cases fit : ShellEvent.Fits (action q)
  · rw [if_pos fit] at atBranch ⊢
    obtain ⟨base,used⟩ := fieldsAfter e.valid fit (write (notice s m) (link s) (b+389)) s
    rw [← publishEq fit] at base used
    have val := (reasonAfter (m:=m) e fit).trans reason
    obtain ⟨y,rep,d1,data⟩ := stepReport e atBranch after fixed fit why (base.trans offset) used val
    have tag := actionStore e.valid fit fixed 16 (by decide) q.tag
    have last := actionStore e.valid fit tag 24 (by decide) why
    obtain ⟨z,f,abi,status,final,foot⟩ := finish e d1 data last
    refine ⟨z,⟨u,pre,w,call,v,check,y,rep,z,f,rfl⟩,abi,status,?_,foot⟩
    simp only [report,failure,if_pos fit]
    exact final
  · rw [if_neg fit] at atBranch ⊢
    obtain ⟨z,f,abi,status,final,foot⟩ := finish e atBranch after fixed
    refine ⟨z,⟨u,pre,w,call,v,check,z,f,rfl⟩,abi,status,?_,foot⟩
    simp only [report,failure,if_neg fit]
    exact final

end Libp2p.OnOpenStream.X86_64
