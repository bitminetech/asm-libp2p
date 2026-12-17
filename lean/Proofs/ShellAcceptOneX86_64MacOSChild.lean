import Proofs.ShellPrepareX86_64Equal
namespace Libp2p.ShellPrepare.X86_64.AcceptedConstructor
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u v : Cpu} {first : Bool} {rc err : Code} {mode prior : ShellFcntl.Flags} {last : Option Code}



def consistent (ans : Result) := ans.value = 0 ↔ ans.error = none

theorem outcome (rc err : Code) :
    rc.setWidth 64 = 0 ↔ (if rc = 0 then none else some err) = none := by
  by_cases zero : rc = 0
  · subst rc;simp
  rw [if_neg zero]
  constructor
  · intro bad
    have z := congrArg (BitVec.setWidth 32) bad
    simp at z
    exact (zero z).elim
  · intro bad;cases bad

def Complete (_b : Word) (s t : Cpu) (ans : Result) (n : Nat) :=
  Preserved s t ∧ Output s t ans ∧ Footprint s t ∧ consistent ans ∧ n ≤ 61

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
      refine Runs.done (stage:=.noSigpipe) (answer:=finish flags code error) f (introPost _ _ _ _ _ ⟨abi,out,foot,outcome _ _,?_⟩)
      exact (show 55 + 6 ≤ 61 by decide)
    · rw [if_neg hrc']
      obtain ⟨y,p,closing⟩ := failure e hw hrc'
      obtain ⟨t,f,abi,out,foot⟩ := done
        (ans:=change (fd s) false (change (fd s) true old 0 err).options rc' err') e p closing rfl
      refine Runs.done (stage:=.cloexec) f (introPost _ _ _ _ _ ⟨abi,out,foot,outcome _ _,?_⟩)
      exact (show 43 + 8 ≤ 61 by decide)
  · rw [if_neg hrc]
    have bad : (rc != 0) = true := bne_iff_ne.mpr hrc
    rw [bad]
    obtain ⟨y,p,closing⟩ := failure e hv hrc
    obtain ⟨t,f,abi,out,foot⟩ := done (ans:=change (fd s) true old rc err) e p closing rfl
    refine Runs.done (stage:=.nonblock) f (introPost _ _ _ _ _ ⟨abi,out,foot,outcome _ _,?_⟩)
    exact (show 21 + 8 ≤ 61 by decide)

end Libp2p.ShellPrepare.X86_64.AcceptedConstructor
