import Proofs.CopyARM64Memory

namespace Libp2p.Copy.ARM64

open Arm64

structure Exit where
  statusSite : Site
  returnSite : Site
  code : Word
  deriving DecidableEq

def success : Exit := ⟨40, 41, 0⟩
def tooSmall : Exit := ⟨42, 43, 1⟩
def invalid : Exit := ⟨44, 45, 2⟩

theorem finish {base : Word} {s : State} (exit : Exit)
    (known : exit = success ∨ exit = tooSmall ∨ exit = invalid)
    (image : ImageLoaded base s.mem) (live : s.status = .Running)
    (entry : s.pc = sitePC base exit.statusSite) :
    ∃ t, Observed base [(sitePC base exit.statusSite, []), (sitePC base exit.returnSite, [])] s t ∧
      t.pc = s.readReg64 .lr ∧ t.readReg64 .x0 = exit.code ∧ t.mem = s.mem ∧ t.status = s.status := by
  let status := (s.writeReg64 .x0 exit.code).advancePC
  let returned := status.setPC (s.readReg64 .lr)
  have next : status.pc = sitePC base exit.returnSite := by
    change s.pc + 4#64 = _
    rw [entry]
    rcases known with rfl | rfl | rfl <;> simp only
      [success, tooSmall, invalid, sitePC, BitVec.add_assoc] <;> rfl
  have effectStatus : (program base).evalInst instructions[exit.statusSite.val]! s = status := by
    rcases known with rfl | rfl | rfl <;> rfl
  have effectReturn : (program base).evalInst instructions[exit.returnSite.val]! status = returned := by
    rcases known with rfl | rfl | rfl <;> rfl
  have one := observe exit.statusSite image live entry
  have two := observe exit.returnSite (show ImageLoaded base status.mem from image)
    (show status.status = .Running from live) next
  rw [effectStatus, entry] at one
  rw [effectReturn, next] at two
  have first : accessAt s exit.statusSite = [] := by rcases known with rfl | rfl | rfl <;> rfl
  have second : accessAt status exit.returnSite = [] := by rcases known with rfl | rfl | rfl <;> rfl
  rw [first] at one
  rw [second] at two
  refine ⟨returned, one.trans two, rfl, ?_, rfl, rfl⟩
  simp [returned, status, State.setPC, State.advancePC, State.writeReg64, State.readReg64,
    RegFile.write, RegFile.read]

theorem observed_fetch {base : Word} {s t : State} {trail : List Event}
    (run : Observed base trail s t) :
    ∀ event ∈ trail, ∃ site : Site, event.1 = sitePC base site := by
  induction run with
  | done => simp
  | step step _ ih =>
    intro event mem
    rcases List.mem_cons.mp mem with head | next
    · cases step with
      | exec pc _ _ => exact ⟨_, by rw [head]; exact pc⟩
    · exact ih event next

theorem observed_first_return {base stop : Word} {s t : State} {trail : List Event}
    (run : Observed base trail s t)
    (outside : ∀ site : Site, stop ≠ sitePC base site) :
    StepsUntil (program base) (fun u => u.pc = stop) s t := by
  induction run with
  | done => exact .refl _
  | step one _ ih =>
    cases one with
    | exec pc live fetched =>
      exact .step (by rw [pc]; exact Ne.symm (outside _)) (.exec live fetched) ih

end Libp2p.Copy.ARM64
