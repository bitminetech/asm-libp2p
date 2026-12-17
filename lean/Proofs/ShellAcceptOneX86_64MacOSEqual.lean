import Proofs.ShellAcceptOneX86_64MacOSConfigure
namespace Libp2p.ShellAcceptOne.X86_64.MacOS
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {τ : Word} {b : Word} {s t u v : Cpu} {m n : Mem} {fd : Word} {err : Code}

theorem assemble (post : Mem → Post) (introPost : ∀ snapshot, Valid snapshot (post snapshot)) : Results post := by
  intro r τ b s e
  obtain ⟨u,seg,requestOK,wait⟩ := launch e
  refine ⟨u,seg,requestOK,?_⟩
  intro v err reply
  have back := acceptReply e wait reply
  by_cases test : returned v = invalid
  · rw [if_pos test]
    obtain ⟨z,g,waitErr,invalidHandle⟩ := rejectHandle e back test
    refine ⟨by simp [opened,test],z,g,recover e (introPost v.mem) waitErr invalidHandle err ?_⟩
    exact (show 4 + 1 + 6 ≤ 85 by decide)
  · rw [if_neg test]
    obtain ⟨z,g,readyOp⟩ := admitHandle e back test
    refine ⟨by simp [opened,test],reply.accepted test,z,g,configure e (introPost v.mem) readyOp test ?_⟩
    exact (show 4 + 1 + 7 ≤ 16 by decide)

theorem equal : Discv5.Baseline.Equal requirements := by
  have ref : ReferenceClaim := assemble _ (fun _ _ _ _ _ _ _ h => ⟨h.2.1,h.2.2.2.1⟩)
  have abi : ABIClaim := assemble _ (fun _ _ _ _ _ _ _ h => h.1)
  have mem : MemoryClaim := assemble _ (fun _ _ _ _ _ _ _ h => h.2.2.1)
  have stop : TerminationClaim := assemble _ (fun _ _ _ _ _ _ _ h => h.2.2.2.2)
  have eff : EffectsClaim := assemble _ (fun _ _ _ _ _ _ _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩)
  have pub : PublicTraceClaim := by
    refine ⟨?_,ShellPrepare.X86_64.equal.publicTrace⟩
    apply assemble
    intro snap τ b s t ans n _ y sp arg fam peer len
    simp [launchTrace,rejectTrace,admitTrace,denyTrace,acceptTrace,abandonTrace,releaseTrace,exitTrace,slot,outerLink,frame,sp,arg,fam,peer,len]
  exact ⟨ref,abi,mem,stop,⟨mem,eff⟩,pub,⟨ref,mem⟩,
    ⟨by decide +kernel,pub,ShellPrepare.X86_64.equal.timing⟩,eff⟩

end Libp2p.ShellAcceptOne.X86_64.MacOS
