import Models.ShellAcceptPendingX86_64WindowsService
import Proofs.ShellAcceptPendingX86_64WindowsConvert
namespace Libp2p.ShellAcceptPending.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {q : Request}


theorem Temporary.inside {x : Word} (h : Temporary s q x) : owned s q x :=
  h.elim (fun wk => .inl wk.1) (fun ex => .inr (.inr (.inr ex)))

theorem Temporary.unused (e : Boundary r b s q) {x : Word} (h : Temporary s q x) :
    ¬Protected s x := by
  rcases h with wk|ex
  · exact wk.2
  rintro ⟨j,_,hi,hit⟩
  exact e.saveFree x ex (slice (by omega : j+8 ≤ 296) hit)

theorem Temporary.disjoint (e : Boundary r b s q) {x : Word} (h : Temporary s q x) :
    ¬output s q x :=
  h.elim (fun wk => e.stackFree _ wk.1) (fun ex hit => (e.eventFree _ hit).2 ex)

def SameSource (s : Cpu) (m n : Mem) :=
  ∀ j : Nat, j < 132 → n.read (desc s+word j) = m.read (desc s+word j)

theorem SameSource.trans {l : Mem} (h : SameSource s m n) (g : SameSource s n l) :
    SameSource s m l := fun j hj => (g j hj).trans (h j hj)

theorem sourceStack (s : Cpu) (j : Nat) (hj : j < 132) :
    Workspace s (desc s+word j) := by
  let k := 48+j/8*8
  have bound : k+8 ≤ 184 := by unfold k; omega
  have low : 48 ≤ k := by unfold k; omega
  refine spaceSlot s k (by omega) (by omega) _ ?_
  refine ⟨j%8,by omega,?_⟩
  unfold desc
  change frame s + word 48 + word j = frame s+word k+word (j%8)
  rw [BitVec.add_assoc,BitVec.add_assoc,← BitVec.ofNat_add,← BitVec.ofNat_add]
  congr 2
  unfold k
  omega

theorem SameSource.output (e : Boundary r b s q) (h : Stable (output s q) m n) :
    SameSource s m n :=
  fun j hj => h _ (e.stackFree _ (sourceStack s j hj).1)

theorem SameSource.value (h : SameSource s m n) : sourceValue s n = sourceValue s m := by

  have read (j k : Nat) (fit : j+k ≤ 132) :
      n.readN (desc s+word j) k = m.readN (desc s+word j) k := by
    apply Mem.readN_congr _ _ _ _
    intro i hi
    simpa only [word,BitVec.ofNat_add,BitVec.add_assoc] using h (j+i) (by omega)
  have h128 := read 128 4 (by decide)
  have h0 := read 0 2 (by decide)
  have h2 := read 2 2 (by decide)
  have h4 := read 4 4 (by decide)
  have h8 := read 8 8 (by decide)
  have h16 := read 16 8 (by decide)
  simp [word] at h128 h0 h2 h4 h8 h16
  simp [sourceValue,Mem.readSize,Size.bytes,h128,h0,h2,h4,h8,h16]

theorem sourceAccepted (args : ReadyArgs s q u) (snap : Mem) (eq : ShellAcceptOne.X86_64.Windows.PeerEq u snap m) :
    SameSource s snap m := by
  intro j hj
  apply eq
  unfold ShellAcceptOne.X86_64.Windows.peerArea ShellAcceptOne.X86_64.Windows.peerPtr ShellAcceptOne.X86_64.Windows.lengthPtr
  rw [args.2.1,args.2.2]
  by_cases lo : j < 128
  · exact .inl ⟨j,lo,rfl⟩
  refine .inr ⟨j-128,by omega,?_⟩
  change desc s + word j = desc s + word 128 + word (j-128)
  rw [BitVec.add_assoc,← BitVec.ofNat_add,Nat.add_sub_of_le (by omega)]

end Libp2p.ShellAcceptPending.X86_64.Windows
