import Proofs.PeerTopicX86_64One
import Proofs.OnStreamCloseX86_64Ready
import Proofs.PeerEvictX86_64Setup
namespace Libp2p.PeerTopic.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 65000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



theorem finishLoop (e : Boundary r b s q) (inv : Inv b s q q.n t)
    (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment r b t (doneEvents b s) u ∧ Preserved s u ∧ u.regs.rax = 0 ∧ u.mem = t.mem := by
  have im := loaded e st
  obtain ⟨pc,live,kept,srcPtr,idx,len,dstPtr,stack⟩ := inv
  let xs : List (Fin 37) := [27, 28, 33, 34]
  have check : Located b t xs ∧ trace t xs = doneEvents b s ∧
      Preserved s (roll t xs) ∧ (roll t xs).regs.rax = 0 ∧ (roll t xs).mem = t.mem := by
    unfold Kept at kept
    have can : canonical (b+119#64) = true := e.c119
    have rt := returnWord e st
    have ca := e.canonicalRet
    unfold ret at rt ca
    simp [Preserved,xs,doneEvents,Kept,trace,Located,roll,effect,effectWith,load,store,plus,permits,
      observationAt,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      OnStreamClose.X86_64.zero,Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,
      PeerEvict.X86_64.carry,OnStreamClose.X86_64.eqFlag,ShellSize.X86_64.trunc_quad,
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),
      (show Value.trunc .d 19#64 = 19#64 by decide),pc,live,kept,idx,len,im,stack,can,rt,ca]
  obtain ⟨loc,tr,out⟩ := check
  have allowed : ∀ o ∈ trace t xs, permits r o := by
    rw [tr]
    simp [doneEvents,permits,e.readReturn]
  exact ⟨_,tr ▸ loc.run e.code allowed,out⟩

theorem body_closed (e : Boundary r b s q) (hf : fits q) (i len : Nat) (bound : i+len=q.n)
    (inv : Inv b s q i t) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment r b t (body b s q i len) u ∧ Preserved s u ∧ u.regs.rax = 0 ∧
      u.mem = fill q Mem.write (dest s.regs.rdi q+40) i t.mem len := by
  induction len generalizing i t with
  | zero =>
    have eq : i = q.n := by omega
    subst i
    exact finishLoop e inv st
  | succ len ih =>
    have hi : i < q.n := by omega
    obtain ⟨z,path,step,mem⟩ := one e hf hi inv st
    have valid : Stable (owned s q) s.mem z.mem := by rw [mem]; exact payloadStable hf st hi
    obtain ⟨u,rest,preserved,ok,h⟩ := ih (i+1) (by omega) step valid
    refine ⟨u,path.append rest,preserved,ok,?_⟩
    rw [h,mem,fill]
    rfl

end Libp2p.PeerTopic.X86_64
