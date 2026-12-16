import Proofs.GSSendPartialSpan
import Proofs.GSSendPartialX86_64Emit
namespace Libp2p.GSSendPartial.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}




open GSRpc (code emit encoding emit_append)


def Partial (b : Word) (s : Cpu) (q : Request) (m : Mem) :=
  Stable (Target s.regs.rdi q) (allocated b s q) m

theorem writable (e : Boundary r b s q) (nz : place q ≠ 0) {x : Word}
    (h : Target s.regs.rdi q x) : Writable r s q x := by
  obtain ⟨i,hi,rfl⟩ := h
  exact ⟨payloadOwned e.valid nz hi,e.payloadWrite nz i hi⟩

theorem allWritable (e : Boundary r b s q) (nz : place q ≠ 0) {x : Word} {n : Nat}
    (h : Offsets s.regs.rdi q x n) : ∀ i < n, Writable r s q (x+word i) :=
  fun i hi => writable e nz (h i hi)

theorem Partial.full (e : Boundary r b s q) (z : Reserved b s q) (nz : place q ≠ 0)
    {m : Mem} (h : Partial b s q m) : Stable (footprint s q) s.mem m :=
  thenWrite z.full (widen h (fun _ t => .inl (.inr (.inl (writable e nz t).1))))

end Libp2p.GSSendPartial.X86_64
