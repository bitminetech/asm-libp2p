import Proofs.GSSendPartialRISCV64Held
import Proofs.GSSendPartialRISCV64Congruence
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
set_option maxHeartbeats 280000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



open SeenFind (AtByte)

structure Reserved (c : Call) (p : Mapping) (s : Machine) : Prop where
  delta : Delta p c.reserve.owned (saved c p s) (allocated c p s)
  placeRead : loadWord p (allocated c p s) (c.input+8) = place c.q
  receipt : loadWord p (allocated c p s) c.input = GSRpc.chunk (rpc c.q)

theorem received {d : GSRpc.RISCV64.Call} (e : GSRpc.RISCV64.Boundary d p s) :
    loadWord p (GSRpc.RISCV64.result d p s) (d.input+8) = GSRpc.place d.q ∧
    loadWord p (GSRpc.RISCV64.result d p s) d.input = GSRpc.chunk d.q := by
  rw [GSRpc.RISCV64.resultEq]
  have ok : d.writable (d.input+8) := .inr (.inl (.inr (.inl rfl)))
  refine ⟨GSRpc.RISCV64.latest e _ ok _,?_⟩
  have head : ∀ x, AtByte d.input 8 x → d.owned x := fun _ h => .inr (.inr (GSRpc.RISCV64.headPart e h))
  refine (GSRpc.RISCV64.preserved e ok head ?_ _).trans ?_
  · intro x hx
    apply apart (p:=d.input) (i:=0) (j:=8) (by decide) (by decide) (by decide)
    simpa [word,GSRpc.word,GSAlloc.word] using hx
  exact (GSRpc.RISCV64.Delta.read e (GSRpc.RISCV64.encodedDelta e) (fun _ h => .inl h)
    head (fun _ h z => e.distinct _ (.inl z) (GSRpc.RISCV64.headPart e h))).trans (GSRpc.RISCV64.receipt e)

theorem Reserved.full (e : Boundary c p s) (z : Reserved c p s) :
    Delta p c.full s (allocated c p s) :=
  ((preparedDelta e).widen (fun _ h => Or.inl (preOwned _ h))).chain z.delta (fun _ h => .inr (.inl h))

theorem allocatedRun (e : Boundary c p s) (a : ReserveArgs c p s t) :
    ∃ u, GSRpc.RISCV64.Boundary c.reserve p t ∧ GSRpc.RISCV64.Run c.reserve p t u ∧
      Ready c p s u 21 (allocated c p s) ∧ Reserved c p s := by
  have before : Delta p c.full s t :=
    ((preparedDelta e).widen (fun _ h => .inl (preOwned _ h))).same a.mem
  have entry := reserveBoundary e a before e.valid.reserve (reserveInputs e)
  obtain ⟨u,run,st,pc,sp,_,_,mem,foot⟩ := GSRpc.RISCV64.verified entry
  have out : (GSRpc.RISCV64.result c.reserve p t).mem = (allocated c p s).mem :=
    rpcEq p c.reserve a.mem
  have delta : Delta p c.reserve.owned (saved c p s) (allocated c p s) := by
    intro x hx
    rw [←out,←mem,←a.mem]
    exact foot x hx
  have data := received entry
  rw [sameRead p out] at data
  have z : Reserved c p s := ⟨delta,data.1,data.2⟩
  exact ⟨u,entry,run,⟨⟨a.stable.viaReserve st,reload e ((z.full e).same (mem.trans out)),pc⟩,sp,mem.trans out⟩,z⟩

theorem localRead (e : Boundary c p s) (z : Reserved c p s)
    {a : Word} (h : ∀ x, AtByte a 8 x → c.localMem.Contains x) :
    loadWord p (allocated c p s) a = loadWord p (spills c p s) a := by
  have loc (x : Word) (hx : AtByte a 8 x) : c.owned x := .inr (.inl (h x hx))
  refine (carry e z.delta (fun _ w => .inr (.inl w)) loc
    (fun x hx w => e.separate x (.inl w) (h x hx))).trans ?_
  exact Delta.read e (editsDelta e) (fun _ w => .inr (.inr (prepOwned e _ w))) loc
    (fun x hx w => e.distinct x (.inr (h x hx)) (prepOwned e _ w))

theorem spillInput (e : Boundary c p s) : loadWord p (spills c p s) (c.frame+16) = c.input := by
  unfold spills
  dsimp only
  refine Eq.trans (preserved e (.inl (.inr (.inr (.inr rfl)))) (fun _ h =>
    .inr (.inl (framePart e (i:=16) (by decide) h))) ?_ _) (latest e _ (.inl (.inr (.inr (.inl rfl)))) _)
  exact fun _ h => GSRpc.separateWords (p:=c.frame) (i:=16) (j:=24) (by decide) (by decide) (by decide) h

theorem eventSaved (e : Boundary c p s) (z : Reserved c p s) :
    loadWord p (allocated c p s) (c.frame+24) = c.eventPtr := by
  rw [localRead e z (a:=c.frame+24) (fun _ h => framePart e (i:=24) (by decide) h),spills]
  exact latest e _ (.inl (.inr (.inr (.inr rfl)))) _

theorem pointers (e : Boundary c p s) (z : Reserved c p s) :
    loadWord p (allocated c p s) (c.frame+8) = c.state ∧
    loadWord p (allocated c p s) (c.frame+16) = c.input := by
  have f := fun x h => framePart e (i:=8) (x:=x) (by decide) h
  rw [localRead e z (a:=c.frame+8) f,localRead e z (a:=c.frame+16) (fun _ h => framePart e (i:=16) (by decide) h)]
  refine ⟨?_,spillInput e⟩
  unfold spills
  dsimp only
  refine (preserved e (.inl (.inr (.inr (.inr rfl)))) (fun _ h => .inr (.inl (f _ h))) ?_ _).trans ?_
  · exact fun _ h => GSRpc.separateWords (p:=c.frame) (i:=8) (j:=24) (by decide) (by decide) (by decide) h
  refine Eq.trans (preserved e (.inl (.inr (.inr (.inl rfl)))) (fun _ h => .inr (.inl (f _ h))) ?_ _) (latest e _ (.inl (.inr (.inl rfl))) _)
  exact fun _ h => GSRpc.separateWords (p:=c.frame) (i:=8) (j:=16) (by decide) (by decide) (by decide) h

end Libp2p.GSSendPartial.RISCV64
