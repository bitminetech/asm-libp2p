import Requirements.GSSendPartialX86_64Equal
import Proofs.GSSendPartialX86_64Trace
namespace Libp2p.GSSendPartial.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}




def Closed (s : Cpu) (q : Request) (m : Mem) := Stable (footprint s q) s.mem m

theorem coversPush (e : Boundary r b s q) (a : Args s t (b-48192) (b+235) (offered b s q)) :
    ∀ x, GSPush.X86_64.owned t q.push x → work s q x := by
  simp only [GSPush.X86_64.owned,GSPush.X86_64.localBytes,GSPush.X86_64.stateBytes,GSPush.X86_64.frame,
    a.stack,a.request,a.state,e.valid.extent]
  rintro x (l|st|v)
  · apply Or.inl
    have eq : frame s-16 = frame s-32 + word 16 := by
      change frame s-16 = frame s-32 + 16
      bv_omega
    rw [eq] at l
    exact asRegion.mp (subrange 16 (by decide) (asRegion.mpr l))
  · exact .inr (.inl st)
  · exact .inr (.inr (asRegion.mp (subrange 8 (by decide) (asRegion.mpr v))))
theorem keptRpc (a : Kept s t) (z : GSRpc.X86_64.Kept t u) : Kept s u := by
  unfold Kept at a ⊢
  unfold GSRpc.X86_64.Kept at z
  simp_all



theorem keptPush (a : Kept s t) (z : GSPush.X86_64.Kept t u) : Kept s u := by
  unfold Kept at a ⊢
  unfold GSPush.X86_64.Kept at z
  simp_all




theorem published (e : Boundary r b s q) (a : Args s t (b-48192) (b+235) (offered b s q))
    (z : Reserved b s q) (nz : place q ≠ 0) :
    ∃ u, GSPush.X86_64.Boundary r (b-48192) t q.push ∧
      GSPush.X86_64.Run r (b-48192) t u q.push ∧
      AtPC s u (b+235) (publish b s q (filled b s q)) ∧
      Closed s q (publish b s q (filled b s q)) := by
  have st : Stable (footprint s q) s.mem t.mem := by
    rw [a.memory]
    exact offeredStable e.valid nz z
  have entry := publishBoundary e a st (pushInput e nz z) (e.valid.publish nz)
  obtain ⟨u,run,abi,_,mem,foot,_⟩ := GSPush.X86_64.verified entry
  have out : GSPush.X86_64.result (b-48192) t q.push = publish b s q (filled b s q) := by
    unfold GSPush.X86_64.result GSPush.X86_64.frame publish
    simp only [a.stack,a.state,a.request,a.memory,offered,GSPush.X86_64.write,write]
    rfl
  refine ⟨u,entry,run,⟨abi.2.1.trans a.link,abi.2.2.2,keptPush a.regs abi.1,
    by rw [abi.2.2.1,a.stack,slotEq],mem.trans out⟩,?_⟩
  rw [←out,←mem]
  exact thenWrite st (widen (P:=GSPush.X86_64.owned t q.push) (m:=t.mem) (n:=u.mem)
    foot (fun x h => workInside s q x (coversPush e a x h)))

theorem allocatedRun (e : Boundary r b s q) (a : Args s t (b+8896) (b+85) (submitted b s q)) :
    ∃ u, GSRpc.X86_64.Boundary r (b+8896) t (rpc q) ∧
      GSRpc.X86_64.Run r (b+8896) t u (rpc q) ∧
      AtPC s u (b+85) (allocated b s q) ∧ Reserved b s q := by
  have st : Stable (footprint s q) s.mem t.mem := by
    rw [a.memory]
    exact submittedStable b s q
  have entry := reserveBoundary e a st (input e) e.valid.reserve
  obtain ⟨u,run,abi,_,mem,_⟩ := GSRpc.X86_64.verified entry
  obtain ⟨out,z⟩ := reserved a entry
  exact ⟨u,entry,run,⟨abi.2.1.trans a.link,abi.2.2.2,keptRpc a.regs abi.1,
    by rw [abi.2.2.1,a.stack,slotEq],mem.trans out⟩,z⟩

end Libp2p.GSSendPartial.X86_64
