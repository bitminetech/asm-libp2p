import Models.QuicEmitX86_64Trace

namespace Libp2p.QuicEmit.X86_64

theorem bounded (q : Request) (e : Edge) : (code q e).length ≤ 28 := by
  obtain ⟨op,s⟩ := e
  cases op <;> simp only [code] <;> try decide

end Libp2p.QuicEmit.X86_64
