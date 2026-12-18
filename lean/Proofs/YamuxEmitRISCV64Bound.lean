import Models.YamuxEmitRISCV64Trace

namespace Libp2p.YamuxEmit.RISCV64

theorem bounded (q : Request) (e : Edge) : (code q e).length ≤ 34 := by
  obtain ⟨op,s⟩ := e
  cases op <;> simp only [code] <;> try decide
  all_goals repeat' first | decide | split

end Libp2p.YamuxEmit.RISCV64
