import Proofs.GSSendMsgSpan
import Proofs.GSSendMsgX86_64Emit
namespace Libp2p.GSSendMsg.X86_64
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

theorem Partial.topic (e : Boundary r b s q) (z : Reserved b s q) (nz : place q ≠ 0)
    {m : Mem} (h : Partial b s q m) : peek m (s.regs.rsi+48) = q.topic :=
  (kept h (fun x a t => e.unaliased x (.inr (writable e nz t).1)
    (requestRange (j:=48) (by decide) a))).trans (z.topic e)

theorem Partial.data (e : Boundary r b s q) (z : Reserved b s q) (nz : place q ≠ 0)
    {m : Mem} (h : Partial b s q m) : peek m (s.regs.rsi+64) = q.dataOff :=
  (kept h (fun x a t => e.unaliased x (.inr (writable e nz t).1)
    (requestRange (j:=64) (by decide) a))).trans (z.data e)

theorem Partial.inner (e : Boundary r b s q) (z : Reserved b s q) (nz : place q ≠ 0)
    {m : Mem} (h : Partial b s q m) : peek m (s.regs.rsi+56) = inner q :=
  (kept h (fun x a t => e.unaliased x (.inr (writable e nz t).1)
    (requestRange (j:=56) (by decide) a))).trans (z.inner e)

theorem Partial.countRead (e : Boundary r b s q) (nz : place q ≠ 0)
    {m : Mem} (h : Partial b s q m) : peek m (topicSlot s.regs.rdi q+16) = count q :=
  (kept h (fun _ a => untouchedLen e.valid nz a)).trans (e.afterReserve nz).1

theorem Partial.dataContents (e : Boundary r b s q) (nz : place q ≠ 0)
    {m : Mem} (h : Partial b s q m) : Content (m.read) s.regs.rdi q := by
  intro i hi
  refine Eq.trans ?_ ((e.afterReserve nz).2.2 i hi)
  exact h _ (untouchedData e.valid nz hi)


theorem Partial.contents (e : Boundary r b s q) (nz : place q ≠ 0)
    {m : Mem} (h : Partial b s q m) : Name (m.read) s.regs.rdi q := by
  intro i hi
  refine Eq.trans ?_ ((e.afterReserve nz).2.1 i hi)
  exact h _ (untouchedName e.valid nz hi)

end Libp2p.GSSendMsg.X86_64
