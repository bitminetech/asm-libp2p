import Proofs.PeerScoreRISCV64ExtraOps
noncomputable section
namespace Libp2p.PeerScore.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Binary64 (File)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
variable {c : Call} {p : Mapping} {s t u : Machine} {f : File}


variable {v : Machine} {i j : Fin 166}

structure Scratch (t u : Machine) : Prop where
  mem : u.mem = t.mem
  gpr : ∀ r, integer r → r ∉ [Register.x5,.x30,.x31] → u.regs.get? r = t.regs.get? r

theorem Preserves.scratch (k : Preserves t u) : Scratch t u :=
  ⟨k.mem,fun r h _ => k.gpr r h⟩

theorem Changed.scratch {r : Register} (k : Changed t u r)
    (ok : r ∈ [Register.x5,.x30,.x31]) : Scratch t u :=
  ⟨k.mem,fun a h n => k.gpr a h (fun eq => n (eq.symm ▸ ok))⟩

theorem Scratch.trans (k : Scratch t u) (q : Scratch u v) : Scratch t v :=
  ⟨q.mem.trans k.mem, fun r h n => (q.gpr r h n).trans (k.gpr r h n)⟩

theorem maskAnd (e : Boundary c p s) (l : Live c p s t i) (f : File) {a b : Bool}
    (x : t.regs.get? .x30 = some (boolWord a)) (y : t.regs.get? .x31 = some (boolWord b))
    (shape : (siteAt i).scalar = .RTYPE (.Regidx 31,.Regidx 30,.Regidx 30,.AND))
    (obs : observe c.base (siteAt i) t = event c.base i)
    (seq : sequentialTarget 0 i = sitePC 0 j) :
    ∃ u, Segment c.base c.caller t f [event c.base i] u f ∧ Live c p s u j ∧
      Changed t u .x30 ∧ u.regs.get? .x30 = some (boolWord (a && b)) := by
  rw [← boolAnd]
  apply l.assign e f .x30 _ rfl (by decide) (by decide) seq obs
  intro file
  rw [shape]
  exact integer_run file _ (GossipOutReady.RISCV64.execute_and _ _ (.Regidx 31) (.Regidx 30)
    (.Regidx 30) _ _ (IdxFind.RISCV64.reg30 _ _ ((prepare_read (by decide)).trans x))
    (IdxFind.RISCV64.reg31 _ _ ((prepare_read (by decide)).trans y)) (IdxFind.RISCV64.put30 _ _))

end Libp2p.PeerScore.RISCV64
