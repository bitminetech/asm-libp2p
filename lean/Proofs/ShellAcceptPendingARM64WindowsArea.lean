import Models.ShellAcceptPendingARM64WindowsService
import Proofs.ShellAcceptPendingARM64WindowsConvert
namespace Libp2p.ShellAcceptPending.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


variable {q : Request}


theorem Temporary.inside {x : Word} (h : Temporary s q x) : owned s q x :=
  h.elim (fun wk => .inl wk.1) (fun ex => .inr (.inr (.inr ex)))

theorem Temporary.unused (e : Boundary b s q) {x : Word} (h : Temporary s q x) :
    ¬Protected s x := by
  rcases h with wk|ex
  · exact wk.2
  rintro ⟨j,_,hi,hit⟩
  exact e.saveFree x ex (slice (by omega : j+8 ≤ 208) hit)

theorem Temporary.disjoint (e : Boundary b s q) {x : Word} (h : Temporary s q x) :
    ¬output s q x :=
  h.elim (fun wk => e.stackFree _ wk.1) (fun ex hit => (e.eventFree _ hit).2 ex)

def SameSource (s : State) (m n : Memory) :=
  ∀ j : Nat, j < 132 → n.cells (desc s+word j) = m.cells (desc s+word j)

theorem SameSource.trans {l : Memory} (h : SameSource s m n) (g : SameSource s n l) :
    SameSource s m l := fun j hj => (g j hj).trans (h j hj)

theorem sourceStack (s : State) (j : Nat) (hj : j < 132) :
    Workspace s (desc s+word j) := by
  let k := 64+j/8*8
  have bound : k+8 ≤ 200 := by unfold k; omega
  have low : 64 ≤ k := by unfold k; omega
  refine spaceSlot s k (by omega) (by omega) _ ?_
  refine ⟨⟨j%8,by omega⟩,?_⟩
  unfold desc
  change frame s + word 64 + word j = frame s+word k+word (j%8)
  rw [BitVec.add_assoc,BitVec.add_assoc,← BitVec.ofNat_add,← BitVec.ofNat_add]
  congr 2
  unfold k
  omega

theorem SameSource.output (e : Boundary b s q) (h : Stable (output s q) m n) :
    SameSource s m n :=
  fun j hj => h.2.2.2 _ (e.stackFree _ (sourceStack s j hj).1)

theorem SameSource.value (h : SameSource s m n) : sourceValue s n = sourceValue s m := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h5 := h 5 (by decide)
  have h6 := h 6 (by decide)
  have h7 := h 7 (by decide)
  have h8 := h 8 (by decide)
  have h9 := h 9 (by decide)
  have h10 := h 10 (by decide)
  have h11 := h 11 (by decide)
  have h12 := h 12 (by decide)
  have h13 := h 13 (by decide)
  have h14 := h 14 (by decide)
  have h15 := h 15 (by decide)
  have h16 := h 16 (by decide)
  have h17 := h 17 (by decide)
  have h18 := h 18 (by decide)
  have h19 := h 19 (by decide)
  have h20 := h 20 (by decide)
  have h21 := h 21 (by decide)
  have h22 := h 22 (by decide)
  have h23 := h 23 (by decide)
  have h128 := h 128 (by decide)
  have h129 := h 129 (by decide)
  have h130 := h 130 (by decide)
  have h131 := h 131 (by decide)
  simp [word] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h128 h129 h130 h131
  simp only [sourceValue,Memory.read64,Memory.read32,Memory.read16,Memory.read8,BitVec.add_assoc]
  simp [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h128,h129,h130,h131]

theorem sourceAccepted (args : ReadyArgs s q u) (snap : Memory) (eq : ShellAcceptOne.ARM64.Windows.PeerEq u snap m) :
    SameSource s snap m := by
  intro j hj
  apply eq
  unfold ShellAcceptOne.ARM64.Windows.peerArea ShellAcceptOne.ARM64.Windows.peerPtr ShellAcceptOne.ARM64.Windows.lengthPtr
  rw [args.2.1,args.2.2]
  by_cases lo : j < 128
  · exact .inl ⟨⟨j,lo⟩,rfl⟩
  refine .inr ⟨⟨j-128,by omega⟩,?_⟩
  change desc s + word j = desc s + word 128 + word (j-128)
  rw [BitVec.add_assoc,← BitVec.ofNat_add,Nat.add_sub_of_le (by omega)]

end Libp2p.ShellAcceptPending.ARM64.Windows
