import Proofs.MeshRemoveRISCV64Called
noncomputable section
namespace Libp2p.MeshRemove.RISCV64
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


variable {P : Address → Prop}

theorem Delta.both (h : Delta p P t u) (a v : Word) :
    Delta p P (storeWord p t a v) (storeWord p u a v) := by
  intro y hy
  have range : List.range 8 = [0,1,2,3,4,5,6,7] := rfl
  simp only [storeWord,patchWord,range,List.foldl_cons,List.foldl_nil,
    VarintLength.RISCV64.patchByte,Std.ExtHashMap.getElem?_insert,h y hy]



theorem outerStack (e : Boundary c p s) :
    Delta p c.stackBytes s (locals c p s) :=
  (stackWrites e).widen fun _ => Or.inl

def scored (c : Call) (p : Mapping) (s : Machine) :=
  ScoreMeshLeave.applyUpdate .riscv64 c.q.departure (storeWord p) c.cell s

theorem afterScore (e : Boundary c p s) (h : Entered c p s t)
    (a : ScoreMeshLeave.RISCV64.Value c.child p t u) :
    Delta p c.stackBytes (scored c p s) u := by
  have d := (outerStack e).same h.mem
  have g : Delta p c.stackBytes (scored c p s) (ScoreMeshLeave.RISCV64.result c.child p t) := by
    change Delta p c.stackBytes (scored c p s) (scored c p t)
    unfold scored ScoreMeshLeave.applyUpdate
    split
    · exact d.both _ _
    · exact d
  exact g.chain (Q:=c.child.localMem.Contains) a.1 fun _ => Or.inr

theorem touched (e : Boundary c p s) : Delta p c.owned s (scored c p s) := by
  have d : Delta p c.owned s s := Delta.refl _ _ _
  unfold scored ScoreMeshLeave.applyUpdate
  split
  · have ok : c.writable (c.cell+40) := .inr (.inr (.inr rfl))
    exact Delta.word e d ok (wordOwned e ok) _
  · exact d

theorem stackInc (c : Call) (a : Word) (h : c.stackBytes a) : c.owned a :=
  h.elim Or.inl (fun k => .inr (.inr k))

theorem untouched (e : Boundary c p s) {a : Word} (ha : c.readable a 8)
    (d : Delta p c.child.localMem.Contains t u) : loadWord p u a = loadWord p t a := by
  apply mapped_equal
  intro i hi
  exact d.view (fun x hx => e.nestedApart x hx a ha i hi)

theorem recover (e : Boundary c p s) (h : Entered c p s t)
    (value : ScoreMeshLeave.RISCV64.Value c.child p t u)
    {a : Word} (r : c.readable a 8) (ne : c.cell+40 ≠ a) :
    loadWord p u a = loadWord p (locals c p s) a := by
  have d : Delta p c.child.localMem.Contains (ScoreMeshLeave.RISCV64.result c.child p t) u := value.1
  rw [untouched e r d]
  change loadWord p (scored c p t) a = _
  unfold scored ScoreMeshLeave.applyUpdate
  split
  · rw [away e (.inr (.inr (.inr rfl))) r ne]
    exact congrFun (sameRead p h.mem) a
  · exact congrFun (sameRead p h.mem) a

end Libp2p.MeshRemove.RISCV64
