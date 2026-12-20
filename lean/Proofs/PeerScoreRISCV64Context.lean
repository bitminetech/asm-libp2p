import Proofs.PeerScoreRISCV64Local
noncomputable section
namespace Libp2p.PeerScore.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Discv5.Baseline
open Discv5.RISCV64.LinuxRAM
open Binary64 (File)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
variable {c : Call} {p : Mapping} {s t u : Machine} {f : File}



structure Context (c : Call) (t : Machine) : Prop where
  peer : t.regs.get? .x9 = some c.a.peer
  now : t.regs.get? .x21 = some c.a.q.now
  output : t.regs.get? .x24 = some c.a.output
  state : t.regs.get? .x25 = some c.a.state

structure Cursor (c : Call) (t : Machine) (i : Nat) : Prop extends Context c t where
  index : t.regs.get? .x18 = some (word c.a.index)
  topic : t.regs.get? .x19 = some (word i)
  limit : t.regs.get? .x20 = some (word c.a.q.topicCount)

variable {i : Nat}

theorem Context.temps (a : Context c t) (k : Temporaries t u) : Context c u :=
  ⟨(k.gpr .x9 (by decide) (by decide)).trans a.peer,
    (k.gpr .x21 (by decide) (by decide)).trans a.now,
    (k.gpr .x24 (by decide) (by decide)).trans a.output,
    (k.gpr .x25 (by decide) (by decide)).trans a.state⟩

theorem Cursor.temps (a : Cursor c t i) (k : Temporaries t u) : Cursor c u i :=
  ⟨a.toContext.temps k,(k.gpr .x18 (by decide) (by decide)).trans a.index,
    (k.gpr .x19 (by decide) (by decide)).trans a.topic,(k.gpr .x20 (by decide) (by decide)).trans a.limit⟩

theorem Frame.temps (a : Frame c p s t) (k : Temporaries t u) : Frame c p s u :=
  a.mem k.mem (k.gpr .x2 (by decide) (by decide))

theorem Frame.live {i : Fin 166} (a : Frame c p s t) (e : Boundary c p s)
    (st : Stable p s t) (pc : t.regs.get? .PC = some (sitePC c.base i)) : Live c p s t i :=
  ⟨st,loaded e a.same,pc⟩

end Libp2p.PeerScore.RISCV64
