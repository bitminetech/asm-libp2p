import Models.YamuxEmitARM64Trace

namespace Libp2p.YamuxEmit.ARM64

theorem bounded (q : Request) (e : Edge) : (code q e).length ≤ 34 := by
  obtain ⟨op,s⟩ := e
  cases op <;> simp only [code] <;> try decide

end Libp2p.YamuxEmit.ARM64
