import Proofs.GSSendPartialX86_64Measure
import Proofs.GSSendPartialX86_64CopyRun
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


theorem fieldAllocated (e : Boundary r b s q) (z : Reserved b s q) (nz : place q ≠ 0)
    {m : Mem} (d : Partial b s q m) {x : Word} (slot : FieldSlot s.regs.rsi x) :
    peek m x = (read s.mem) x ∧ r.read x 8 := by
  obtain ⟨i,lo,hi,al,rfl⟩ := slot
  have req (x : Word) (h : AtByte (s.regs.rsi+word i) 8 x) := requestRange (s:=s) hi h
  refine ⟨?_,(e.request i al hi).1⟩
  refine (kept d (fun x h w => e.unaliased x (.inr (writable e nz w).1) (req x h))).trans ?_
  refine (kept z.stable ?_).trans (Eq.trans (argsRead e i hi) ?_)
  · intro x hx
    rintro (w|w|w)
    · exact (e.inner x w).2.2 (req _ hx)
    · exact e.unaliased x (.inr w) (req _ hx)
    obtain ⟨⟨j,hj⟩,rfl⟩ := hx
    obtain ⟨k,hk,he⟩ := w
    simp only [BitVec.add_assoc,BitVec.add_right_inj,word,GSRpc.word,GSAlloc.word,← BitVec.ofNat_add] at he
    have eq := congrArg BitVec.toNat he
    simp only [BitVec.toNat_ofNat] at eq
    omega
  rw [savedEq]
  refine (freshWord (m:=sized s q) (x:=s.regs.rsi+word i) (y:=s.regs.rsi+24) 10 ?_).trans ?_
  · exact fun _ h => slotApart (p:=s.regs.rsi) (j:=24) hi (by decide) (by omega) h
  refine (freshWord (m:=buffered s q) (x:=s.regs.rsi+word i) (y:=s.regs.rsi+16) (rpc q).length ?_).trans ?_
  · exact fun _ h => slotApart (p:=s.regs.rsi) (j:=16) hi (by decide) (by omega) h
  exact (fieldSpilled e ⟨i,lo,hi,al,rfl⟩).1

theorem contentRead (e : Boundary r b s q) (z : Reserved b s q) (nz : place q ≠ 0)
    {m : Mem} (d : Partial b s q m) : Content (Mem.read m) (eventPtr s) q := by
  intro f hf i hi
  refine Eq.trans ?_ (e.content f hf i hi)
  have bound := e.valid.within f hf
  have atEvent : Region (eventPtr s) q.extent (eventPtr s+f.offset+word i) := by
    refine ⟨f.offset.toNat + i,by omega,?_⟩
    simp [word,GSRpc.word,GSAlloc.word,BitVec.ofNat_add,BitVec.add_assoc]
  have outside : ¬footprint s q (eventPtr s+f.offset+word i) :=
    fun h => e.eventSeparate _ h atEvent
  exact (d.full e z nz) _ outside

end Libp2p.GSSendPartial.X86_64
