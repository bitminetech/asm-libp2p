import Proofs.ShellPrepareARM64Equal
namespace Libp2p.ShellPrepare.ARM64.AcceptedConstructor
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u v : State} {m n : Memory} {first : Bool} {rc err : Code} {mode prior : ShellFcntl.Flags} {last : Option Code}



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

theorem done {xs : List Observation} {ans : Result} (e : Boundary b s)
    (seg : Single b u xs v) (h : Closing b s rc v) (ha : ans.value = rc.setWidth 64) :
    ∃ t, Single b u (xs ++ exitTrace b s) t ∧ Preserved s t ∧ Output s t ans ∧ Stable (owned s) s.mem t.mem := by
  obtain ⟨t,g,abi,status,mem⟩ := close e h
  refine ⟨t,chain seg g,abi,⟨status,?_⟩,?_⟩
  · rw [mem,h.value,ha]
  · rw [mem]
    exact h.saved.1

def Complete (_b : Word) (s t : State) (ans : Result) (n : Nat) :=
  Preserved s t ∧ Output s t ans ∧ Stable (owned s) s.mem t.mem ∧ consistent ans ∧ n ≤ 63

theorem assemble (post : Post) (introPost : ∀ b s t ans n, Complete b s t ans n → post b s t ans n) :
    Results post := by
  intro b s old e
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
      exact (show 56 + 7 ≤ 63 by decide)
    · rw [if_neg hrc']
      obtain ⟨y,p,closing⟩ := failure e hw hrc'
      obtain ⟨t,f,abi,out,foot⟩ := done
        (ans:=change (fd s) false (change (fd s) true old 0 err).options rc' err') e p closing rfl
      refine Runs.done (stage:=.cloexec) f (introPost _ _ _ _ _ ⟨abi,out,foot,outcome _ _,?_⟩)
      exact (show 46 + 7 ≤ 63 by decide)
  · rw [if_neg hrc]
    have bad : (rc != 0) = true := bne_iff_ne.mpr hrc
    rw [bad]
    obtain ⟨y,p,closing⟩ := failure e hv hrc
    obtain ⟨t,f,abi,out,foot⟩ := done (ans:=change (fd s) true old rc err) e p closing rfl
    refine Runs.done (stage:=.nonblock) f (introPost _ _ _ _ _ ⟨abi,out,foot,outcome _ _,?_⟩)
    exact (show 24 + 7 ≤ 63 by decide)

end Libp2p.ShellPrepare.ARM64.AcceptedConstructor
