import Proofs.GSSendPartialRISCV64Check
noncomputable section
namespace Libp2p.GSSendPartial.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



open SeenFind (AtByte)
open GSRpc (emit)
open MsPut.RISCV64 (writeByte)
theorem bytesDelta (e : Boundary c p s) (nz : place c.q ≠ 0) :
    Delta p c.heap.Contains (allocated c p s) (bytes c p s) := by
  apply emitDelta (Delta.refl _ _ _)
  intro i hi
  exact payloadPart e nz ⟨i,hi,rfl⟩

theorem bytesPeer (e : Boundary c p s) (z : Reserved c p s) (nz : place c.q ≠ 0) :
    loadWord p (bytes c p s) (c.input+40) = word c.q.push.peer := by
  have arg (x : Word) (h : AtByte (c.input+40) 8 x) := argPart e (i:=40) (by decide) h
  have own (x : Word) (h : AtByte (c.input+40) 8 x) : c.owned x := .inr (.inr (arg x h))
  refine (Delta.read e (bytesDelta e nz) (fun _ w => .inl w) own
    (fun x h w => e.distinct x (.inl w) (arg x h))).trans ?_
  exact (carry e z.delta (fun _ w => .inr (.inl w)) own
    (fun x h w => e.peerSeparate x w h)).trans (peer e)

theorem fillEq (c : Call) (p : Mapping) (s : Machine) :
    filled c p s = storeWord p (bytes c p s) (c.input+8) (word c.q.push.peer) := by
  simp only [filled,fill,bytes,Call.origin]

theorem w8 (c : Call) : c.writable (c.input+8) := .inr (.inl (.inr (.inl rfl)))

theorem pushInputsAt (e : Boundary c p s) (z : Reserved c p s) (nz : place c.q ≠ 0) :
    GSPush.Inputs (loadWord p (filled c p s)) c.state c.input c.q.push := by
  apply pushInputs e.valid nz (e.metadata nz)
  · rw [fillEq]
    have head : ∀ x, AtByte c.input 8 x → c.owned x := fun _ h => .inr (.inr (headPart e h))
    refine (preserved e (w8 c) head ?_ _).trans ?_
    · intro x hx
      apply apart (p:=c.input) (i:=0) (j:=8) (by decide) (by decide) (by decide)
      simpa [word,GSRpc.word,GSAlloc.word] using hx
    exact (Delta.read e (bytesDelta e nz) (fun _ h => .inl h)
      head (fun _ h w => e.distinct _ (.inl w) (headPart e h))).trans z.receipt
  rw [fillEq]
  exact latest e _ (w8 c) _

def modifications (c : Call) (x : Address) := c.heap.Contains x ∨ c.arg.Contains x
theorem filledDelta (e : Boundary c p s) (nz : place c.q ≠ 0) :
    Delta p (modifications c) (allocated c p s) (filled c p s) := by
  rw [fillEq]
  exact Delta.set e ((bytesDelta e nz).widen (fun _ h => .inl h)) (w8 c)
    (fun _ h => .inr (argPart e (i:=8) (by decide) h)) _

theorem fillFull (e : Boundary c p s) (z : Reserved c p s) (nz : place c.q ≠ 0) :
    Delta p c.full s (filled c p s) :=
  (z.full e).chain (filledDelta e nz) (fun _ h => .inl (h.imp_right Or.inr))

end Libp2p.GSSendPartial.RISCV64
