import Requirements.ConnTeardownRISCV64Pairs
import Proofs.ConnTeardownRISCV64Unique
noncomputable section

namespace Libp2p.ConnTeardown.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


variable {f g : Machine}

theorem KillRun.pair {w : StreamKill.Request} (x : KillRun c p w s t) (y : KillRun c p w f g) :
    KillPair c p w (s,t) (f,g) := by
  have claim : StreamKill.RISCV64.PublicTraceClaim := StreamKill.RISCV64.equal.publicTrace
  obtain ⟨_,_,_,_,same⟩ := claim _ p p _ _ x.entry y.entry
  exact ⟨x.ran,y.ran,same _ _ x.ran y.ran⟩

theorem RestartRun.pair (x : RestartRun c p s t) (y : RestartRun c p f g) :
    UpPair c p (s,t) (f,g) := by
  exact ⟨x.ran,y.ran⟩

theorem DepartRun.pair (x : DepartRun c p s t) (y : DepartRun c p f g) :
    DownPair c p (s,t) (f,g) := by
  have claim : PeerDown.RISCV64.PublicTraceClaim := PeerDown.RISCV64.equal.publicTrace
  obtain ⟨xs,plan,d,e,a,b,xa,yb,matched⟩ := claim p p _ _ _ x.entry y.entry
  obtain ⟨_,_,_,_,_,_,_,_,_,_,detX⟩ := PeerDown.RISCV64.verified x.entry
  obtain ⟨_,_,_,_,_,_,_,_,_,_,detY⟩ := PeerDown.RISCV64.verified y.entry
  obtain ⟨_,_,_,rx,_⟩ := x.run
  obtain ⟨_,_,_,ry,_⟩ := y.run
  have ex := (detX _ _ _ _ xa).trans (detX _ _ _ _ rx).symm
  have ey := (detY _ _ _ _ yb).trans (detY _ _ _ _ ry).symm
  subst a b
  exact ⟨xs,plan,d,e,xa,yb,matched⟩

theorem SearchRun.pair (x : SearchRun c p s t) (y : SearchRun c p f g) :
    SearchPair c p (s,t) (f,g) := by
  have claim : PeerOther.RISCV64.PublicTraceClaim := PeerOther.RISCV64.equal.publicTrace
  obtain ⟨_,_,_,_,same⟩ := claim _ _ _ _ _ _ _ _ _ _ _ _ x.entry y.entry
    ((readView _ _ _).trans (x.key.trans (y.key.symm.trans (readView _ _ _).symm)))
  exact same

theorem ActionRun.pair (x : ActionRun c p s t) (y : ActionRun c p f g) :
    ActionPair c p (s,t) (f,g) := by
  exact ⟨x.ran,y.ran⟩

theorem FreeRun.pair (x : FreeRun c p s t) (y : FreeRun c p f g) :
    FreePair c p (s,t) (f,g) := by
  exact ⟨x.ran,y.ran⟩


end Libp2p.ConnTeardown.RISCV64
