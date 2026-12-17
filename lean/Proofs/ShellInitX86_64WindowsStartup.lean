import Proofs.ShellInitX86_64WindowsCommon
namespace Libp2p.ShellInit.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}
open ShellLayout (Params valid rounded stride pollOffset entriesOffset)

theorem linkFacts (call : StartupCall b s m u) :
    ShellWsaStart.X86_64.ret u = b+166 ∧ Stable (body s) m u.mem := by
  obtain ⟨_,_,stk,_,_,mem⟩ := call
  constructor
  · rw [ShellWsaStart.X86_64.ret,stk,mem,readStored]
  · rw [mem]
    have h : Stable (body s) m m := fun _ _ => rfl
    exact h.word (fun _ hit => linkBody hit)

theorem success (e : Boundary r b s) (os : Platform r b s)
    (room : Room (context s) (size s) (params s)) (refs : Nat) (x : Cpu)
    (call : StartupCall b s (initialMemory store (params s) (cached b s) (context s)) x)
    (st : Stable (output s) (cached b s) (initialMemory store (params s) (cached b s) (context s))) :
    Startup verified r b s x refs := by
  have fresh : (initialMemory store (params s) (cached b s) (context s)).readSize .q (context s+72) = 0 :=
    by unfold initialMemory store; dsimp only; rw [readStored]
  obtain ⟨entry,stable⟩ := startOK e os room call st fresh
  obtain ⟨u,before,ready,sent⟩ := ShellWsaStart.X86_64.send entry
  have stk := call.2.2.1
  have ctx := call.2.2.2.2.1
  refine ⟨entry,stk,ctx,u,before,ready,fun _ other => ShellWsaStart.X86_64.segment_unique other before rfl,?_⟩
  intro v rc more reply
  obtain ⟨y,tail,⟨kept,back,sp,live⟩,⟨status,flag,count⟩,foot,cost⟩ := ShellWsaStart.X86_64.complete entry sent reply
  have held := call.2.2.2.1
  have change : Stable (ShellWsaStart.X86_64.owned x) x.mem y.mem := by
    exact fun p h => foot p (fun tmp => h (.inl tmp)) (.inr fun hit => h (.inr hit))
  have full := thenWrite stable (widen change (fun _ hit => within room call hit))
  have exit : Exit b s y.mem (ShellWsaStart.reference refs rc).status y := by
    refine ⟨⟨?_,live,?_,combine held kept,rfl⟩,status⟩
    · rw [back,(linkFacts call).1]
      rfl
    · simp [sp,stk,link,BitVec.sub_add_cancel]
  obtain ⟨t,last,abi,code,mem⟩ := leave e exit full
  have good : action (params s) (size s) = .initialize := by
    simp [action,room.ok,Nat.not_lt.mpr room.fits]
  refine ⟨y,tail,cost,t,last,abi,?_,?_,enough b s room (Nat.le_trans cost.1 (by decide)),observable b s⟩
  · intro p far
    rw [mem]
    exact full p far
  · rw [ShellWsaStart.X86_64.field,ctx] at flag
    simp only [Output,result,good,↓reduceIte]
    refine ⟨code,count,cached b s,(cacheOK b s),by rw [mem];exact flag,?_⟩
    intro p noStack noFlag
    have localOut : ¬ShellWsaStart.X86_64.privateBytes x p :=
      fun hit => noStack (.inr (internal stk hit))
    have flagOut : ¬Region (ShellWsaStart.X86_64.field x) 8 p := by
      rw [ShellWsaStart.X86_64.field,ctx]; exact noFlag
    rw [mem,foot p localOut (.inr flagOut)]
    exact (linkFacts call).2 p (fun h => noStack (.inl h))

end Libp2p.ShellInit.X86_64.Windows
