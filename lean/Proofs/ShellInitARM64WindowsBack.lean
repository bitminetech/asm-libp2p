import Proofs.ShellInitARM64WindowsCache
namespace Libp2p.ShellInit.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}
open ShellLayout (Params valid rounded stride pollOffset entriesOffset)

def Returned (b : Word) (s v : State) :=
  StateAt b s 20 (cached b s) v ∧
  v.readReg64 .x0 = (ShellLayout.reference (params s)).status

theorem invoke (e : Boundary b s) (sent : Sent b s u) :
    ∃ v, ShellLayout.ARM64.Entry (layoutBase b) u ∧
      ShellLayout.ARM64.Run (layoutBase b) u v ∧ Returned b s v := by
  obtain ⟨ok,eq⟩ := callOK e sent
  have run := ShellLayout.ARM64.observed_steps _ _ ok
  have kept := leafKept ok run
  obtain ⟨res,mem,pc,alive⟩ := ShellLayout.ARM64.refinement _ _ ok
  obtain ⟨_,live,stk,held,_,outPtr,lr,savedMem⟩ := sent
  rw [eq] at res
  rw [ShellLayout.ARM64.referenceMemory,eq,savedMem,outPtr] at mem
  simp only [ShellLayout.reference] at mem
  refine ⟨_,ok,run,⟨?_,?_,?_,?_,?_⟩,res⟩
  · exact pc.trans lr
  · exact alive.trans live
  · exact (ShellLayout.ARM64.register_frame _ _ ok 18 (by decide)).1.trans stk
  · exact ⟨fun j l h => (kept.1 j l h).trans (held.1 j l h),
      fun j l h => (kept.2.1 j l h).trans (held.2.1 j l h),kept.2.2.trans held.2.2⟩
  · unfold cached
    split <;> rename_i cond <;> simpa only [cond,↓reduceIte,required] using mem

theorem stableFields (e : Boundary b s) (st : Stable (output s) m n)
    (j : Nat) (hj : j+8 ≤ 80) :
    n.read64 (frame s+word j) = m.read64 (frame s+word j) := by
  apply fixed st
  intro x hit
  apply e.stackFree
  left
  exact slice hj hit

theorem stableValues (e : Boundary b s) (st : Stable (output s) m n)
    (vals : Values s m) : Values s n := by
  have h0 := stableFields e st 32 (by decide)
  have h1 := stableFields e st 40 (by decide)
  have h2 := stableFields e st 48 (by decide)
  have h3 := stableFields e st 56 (by decide)
  have h4 := stableFields e st 64 (by decide)
  have h5 := stableFields e st 72 (by decide)
  simp [word] at h0 h1 h2 h3 h4 h5
  simpa [Values,layout,BitVec.add_assoc,word,BitVec.reduceAdd,h0,h1,h2,h3,h4,h5] using vals

end Libp2p.ShellInit.ARM64.Windows
