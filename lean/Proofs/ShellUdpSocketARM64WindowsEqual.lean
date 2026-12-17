import Proofs.ShellUdpSocketARM64WindowsConfigure
namespace Libp2p.ShellUdpSocket.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory} {fd : Word} {err : Code}

theorem assemble (post : Post) (introPost : Valid post) : Results post := by
  intro b s e
  obtain ⟨u,seg,requestOK,wait⟩ := launch e
  refine ⟨u,seg,requestOK,?_⟩
  intro v err reply
  have back := wait.resumeAt e reply
  by_cases test : returned v = invalid
  · rw [if_pos test]
    obtain ⟨z,g,waitErr,invalidHandle⟩ := rejectHandle e back test
    refine ⟨by simp [opened,test],z,g,recover e introPost waitErr invalidHandle err ?_⟩
    exact (show 7 + 1 + 5 ≤ 65 by decide)
  · rw [if_neg test]
    obtain ⟨z,g,readyOp⟩ := admitHandle e back test
    refine ⟨by simp [opened,test],z,g,configure e introPost readyOp test ?_⟩
    exact (show 7 + 1 + 6 ≤ 16 by decide)

theorem equal : Discv5.Baseline.Equal requirements := by
  have ref : ReferenceClaim := assemble _ (fun _ _ _ _ _ h => h.2.1)
  have abi : ABIClaim := assemble _ (fun _ _ _ _ _ h => h.1)
  have mem : MemoryClaim := assemble _ (fun _ _ _ _ _ h => h.2.2.1)
  have stop : TerminationClaim := assemble _ (fun _ _ _ _ _ h => h.2.2.2)
  have eff : EffectsClaim := assemble _ (fun _ _ _ _ _ h => ⟨h.1,h.2.1,h.2.2.1⟩)
  have pub : PublicTraceClaim := by
    refine ⟨?_,ShellNonblock.ARM64.equal.publicTrace,ShellNoConnreset.ARM64.equal.publicTrace⟩
    apply assemble
    intro b s t ans n _ y sp arg fam
    simp [launchTrace,rejectTrace,admitTrace,denyTrace,acceptTrace,abandonTrace,releaseTrace,exitTrace,ignoreTrace,slot,frame,sp,arg,fam]
  exact ⟨ref,abi,mem,stop,⟨mem,eff⟩,pub,⟨ref,mem⟩,
    ⟨by decide +kernel,pub,ShellNonblock.ARM64.equal.timing,ShellNoConnreset.ARM64.equal.timing⟩,eff⟩

end Libp2p.ShellUdpSocket.ARM64.Windows
