import Proofs.ShellInitX86_64WindowsCache
namespace Libp2p.ShellInit.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}
open ShellLayout (Params valid rounded stride pollOffset entriesOffset)

def Returned (b : Word) (s v : Cpu) :=
  StateAt b s 17 (cached b s) v ∧
  v.regs.rax = (ShellLayout.reference (params s)).status

theorem invoke (e : Boundary r b s) (sent : Sent b s u) :
    ∃ v, ShellLayout.X86_64.Entry (layoutBase b) u ∧
      ShellLayout.X86_64.Run (layoutBase b) u v ∧ Returned b s v := by
  obtain ⟨ok,eq⟩ := callOK e sent
  have run := ShellLayout.X86_64.observed_steps _ _ ok
  have kept := leafKept ok run
  obtain ⟨res,mem,pc,sp,alive⟩ := ShellLayout.X86_64.refinement _ _ ok
  obtain ⟨_,live,stk,held,_,outPtr,savedMem⟩ := sent
  rw [eq] at res
  rw [ShellLayout.X86_64.referenceMemory,eq,savedMem,outPtr] at mem
  simp only [ShellLayout.reference] at mem
  refine ⟨_,ok,run,⟨?_,?_,?_,?_,?_⟩,res⟩
  · rw [pc,savedMem,stk,initial,readStored]
    rfl
  · exact alive
  · simp [sp,stk,link,BitVec.sub_add_cancel]
  · exact combine held kept
  · unfold cached
    split <;> rename_i cond <;> simpa only [cond,↓reduceIte,required] using mem

theorem stableFields (e : Boundary r b s) (st : Stable (output s) m n)
    (j : Nat) (hj : j+8 ≤ 56) :
    n.readSize .q (frame s+word j) = m.readSize .q (frame s+word j) := by
  apply fixed st
  intro x hit
  apply e.stackFree
  left
  have shift : frame s + word j = link s + word (8+j) := by
    simp [link,word,BitVec.ofNat_add,← BitVec.add_assoc,BitVec.sub_add_cancel]
  rw [shift] at hit
  exact slice (k:=8+j) (by omega) hit

theorem stableValues (e : Boundary r b s) (st : Stable (output s) m n)
    (vals : Values s m) : Values s n := by
  have h0 := stableFields e st 0 (by decide)
  have h1 := stableFields e st 8 (by decide)
  have h2 := stableFields e st 16 (by decide)
  have h3 := stableFields e st 24 (by decide)
  have h4 := stableFields e st 32 (by decide)
  have h5 := stableFields e st 40 (by decide)
  simp [word] at h0 h1 h2 h3 h4 h5
  simpa [Values,layout,BitVec.add_assoc,word,BitVec.reduceAdd,h0,h1,h2,h3,h4,h5] using vals

end Libp2p.ShellInit.X86_64.Windows
