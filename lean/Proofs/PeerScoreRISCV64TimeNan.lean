import Proofs.PeerScoreRISCV64Scratch
noncomputable section
namespace Libp2p.PeerScore.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Binary64 (File)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
variable {c : Call} {p : Mapping} {s t u : Machine} {f : File}


theorem canonical74 (e : Boundary c p s) (l : Live c p s t 74) (f : File) :
    ∃ u, Segment c.base c.caller t f [event c.base 74,event c.base 75,event c.base 76] u
      (setD f 10 0x7ff8000000000000) ∧ Live c p s u 77 ∧ Scratch t u := by
  obtain ⟨a,run1,l1,keep1,x⟩ := l.assign (j:=75) e f .x30 (0xfff000#64)
    rfl (by decide) (by decide) rfl rfl
    (fun g => integer_run g _ (ShellSize.RISCV64.execute_lui _ (.Regidx 30) 4095 _
      (IdxFind.RISCV64.put30 _ _)))
  obtain ⟨b,run2,l2,keep2,y⟩ := l1.assign (j:=76) e f .x30 (0x7ff8000000000000#64)
    rfl (by decide) (by decide) rfl rfl
    (fun g => integer_run g _ (shift39 _ _ (.Regidx 30) (.Regidx 30) 0xfff000
      (IdxFind.RISCV64.reg30 _ _ ((prepare_read (by decide)).trans x)) (IdxFind.RISCV64.put30 _ _)))
  obtain ⟨u,run3,live,pr⟩ := l2.move (j:=77) e f .left (.Regidx 30) 0x7ff8000000000000 rfl
    (IdxFind.RISCV64.reg30 _ _ ((prepare_read (by decide)).trans y)) rfl rfl
  exact ⟨u,(run1.append run2).append run3,live,
    ((keep1.scratch (by decide)).trans (keep2.scratch (by decide))).trans pr.scratch⟩

end Libp2p.PeerScore.RISCV64
