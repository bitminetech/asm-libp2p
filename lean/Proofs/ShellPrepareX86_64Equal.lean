import Proofs.ShellPrepareX86_64Store
import Proofs.PeerEvictX86_64Memory
namespace Libp2p.ShellPrepare.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u v : Cpu} {first : Bool} {rc err : Code} {mode prior : ShellFcntl.Flags} {last : Option Code}


def Complete (_b : Word) (s t : Cpu) (ans : Result) (n : Nat) :=
  Preserved s t ∧ Output s t ans ∧ Footprint s t ∧ n ≤ 61

theorem assemble (post : Post) (introPost : ∀ b s t ans n, Complete b s t ans n → post b s t ans n) :
    Results post := by
  intro r b s old e
  obtain ⟨u,lead,h⟩ := start e
  apply call (next:=second (fd s)) e lead h
  intro v rc err hv
  dsimp only
  by_cases hrc : rc = 0
  · subst rc
    simp only [if_true,ne_eq,not_true_eq_false,decide_false,Bool.and_false,
      bne_self_eq_false,Bool.false_eq_true,if_false]
    obtain ⟨u',g,h'⟩ := another e hv
    apply call (next:=finalOption (fd s)) e g h'
    intro w rc' err' hw
    dsimp only
    by_cases hrc' : rc' = 0
    · subst rc'
      simp only [if_true,Bool.false_and,Bool.false_eq_true,if_false]
      obtain ⟨a,p,ready,waiting⟩ := issue e hw
      refine Runs.option p ready ?_
      intro x code error flag last reply
      obtain ⟨y,g,closing⟩ := stored e ready waiting reply
      let flags := (change (fd s) false (change (fd s) true old 0 err).options 0 err').options
      obtain ⟨t,f,abi,out,foot⟩ := done (ans:=finish flags code error) e g closing rfl
      have setting : ({flags with noSigpipe := flag} : Options) = (finish flags code error).options := by
        rw [reply.setting]
        by_cases good : code = 0
        · subst code;rfl
        · simp only [finish,if_neg good];rfl
      rw [setting,reply.error]
      refine Runs.done (stage:=.noSigpipe) (answer:=finish flags code error) f (introPost _ _ _ _ _ ⟨abi,out,foot,?_⟩)
      exact (show 55 + 6 ≤ 61 by decide)
    · rw [if_neg hrc']
      obtain ⟨y,p,closing⟩ := failure e hw hrc'
      obtain ⟨t,f,abi,out,foot⟩ := done
        (ans:=change (fd s) false (change (fd s) true old 0 err).options rc' err') e p closing rfl
      refine Runs.done (stage:=.cloexec) f (introPost _ _ _ _ _ ⟨abi,out,foot,?_⟩)
      exact (show 43 + 8 ≤ 61 by decide)
  · rw [if_neg hrc]
    have bad : (rc != 0) = true := bne_iff_ne.mpr hrc
    rw [bad]
    obtain ⟨y,p,closing⟩ := failure e hv hrc
    obtain ⟨t,f,abi,out,foot⟩ := done (ans:=change (fd s) true old rc err) e p closing rfl
    refine Runs.done (stage:=.nonblock) f (introPost _ _ _ _ _ ⟨abi,out,foot,?_⟩)
    exact (show 21 + 8 ≤ 61 by decide)

theorem equal : Discv5.Baseline.Equal requirements := by
  have ref : ReferenceClaim := assemble _ (fun _ _ _ _ _ h => h.2.1)
  have abi : ABIClaim := assemble _ (fun _ _ _ _ _ h => h.1)
  have mem : MemoryClaim := assemble _ (fun _ _ _ _ _ h => h.2.2.1)
  have stop : TerminationClaim := assemble _ (fun _ _ _ _ _ h => h.2.2.2)
  have eff : EffectsClaim := assemble _ (fun _ _ _ _ _ h => ⟨h.1,h.2.1,h.2.2.1⟩)
  have pub : PublicTraceClaim := by
    apply assemble
    intro b s t ans n _ y fr arg dst sock sp first stage opts
    simp [leading,beginCall,checkFirst,checkSecond,more,childBefore,childAfter,
      incoming,sendOption,suffix,store,exitTrace,command,value,link,sp,fr,arg,dst,sock]
  have timing : ShellFcntl.X86_64.requirements.timing := ShellFcntl.X86_64.equal.timing
  exact ⟨ref,abi,mem,stop,⟨mem,eff⟩,pub,⟨ref,mem⟩,⟨by decide +kernel,pub,timing⟩,eff⟩

end Libp2p.ShellPrepare.X86_64
