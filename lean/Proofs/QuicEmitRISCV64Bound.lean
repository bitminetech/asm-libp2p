import Models.QuicEmitRISCV64Trace

namespace Libp2p.QuicEmit.RISCV64

theorem bounded (q : Request) (e : Edge) : (code q e).length ≤ 28 := by
  obtain ⟨op,s⟩ := e
  cases op <;> simp only [code] <;> try decide
  all_goals repeat' first | decide | split

end Libp2p.QuicEmit.RISCV64
