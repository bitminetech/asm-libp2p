import Proofs.GSSendIdsRISCV64Equal
import Proofs.GSIDontWantRISCV64Ready
noncomputable section
namespace Libp2p.GSIDontWant.RISCV64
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


variable {cur cell count : Word} {x : Entry} {m : Machine} {n : Nat}

theorem childEq (p : Mapping) (d : GSSendIds.RISCV64.Call) (eq : s.mem = t.mem) :
    (GSSendIds.RISCV64.result d p s).mem = (GSSendIds.RISCV64.result d p t).mem := by
  have spill : (GSSendIds.RISCV64.spills d p s).mem = (GSSendIds.RISCV64.spills d p t).mem :=
    storeEq (storeEq (storeEq (storeEq eq d.frame d.caller p) (d.frame+8) d.state p)
      (d.frame+16) d.input p) (d.frame+24) d.state p
  have alloc := GSSendIds.RISCV64.rpcEq p d.reserve
    (storeEq (storeEq spill (d.input+16) (word (GSSendIds.payload d.q).length) p) (d.input+24) 3 p)
  unfold GSSendIds.RISCV64.result GSSendIds.reference
  split
  · exact alloc
  · exact GSSendIds.RISCV64.pushEq p d.publish (storeEq
      (GSSendIds.RISCV64.emitEq p (GSSendIds.address d.state d.q) (GSSendIds.payload d.q) alloc)
      (d.input+8) (word d.q.push.peer) p)

theorem spillRest (e : Boundary c p s) (st : Delta p c.rest (spills c p s) m)
    (cur : Word) (n : Nat) (cell : Word) :
    Delta p c.rest (spills c p s) (spilled c p cur n cell m) := by
  have step {a : Word} {v : Machine} (d : Delta p c.rest (spills c p s) v)
      (i : Nat) (lo : 32 ≤ i) (hi : i+8 ≤ 80) (eq : a = c.frame+word i)
      (ok : c.writable a) (x : Word) : Delta p c.rest (spills c p s) (storeWord p v a x) := by
    apply Delta.word e d ok _ x
    intro j hj
    subst a
    exact .inl (tailPart lo hi ⟨⟨j,hj⟩,rfl⟩)
  have d0 := step st 32 (by decide) (by decide) rfl (.inl (.inr (.inr (.inr (.inl rfl)))) : c.writable (c.frame+32)) (word n)
  have d1 := step d0 40 (by decide) (by decide) rfl (.inl (.inr (.inr (.inr (.inr (.inl rfl))))) : c.writable (c.frame+40)) cur
  have d2 := step d1 48 (by decide) (by decide) rfl (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) : c.writable (c.frame+48)) cell
  exact d2

theorem passedEdits (e : Boundary c p s) (cur : Word) (n : Nat) (cell : Word) (m : Machine) :
    Delta p c.edits (spilled c p cur n cell m) (passed c p cur n cell m) := by
  refine Delta.word e (Delta.refl _ _ _) (.inr rfl) ?_ _
  intro i hi
  apply Or.inr; apply Or.inr
  have h := region_contains_offset _ e.bufferValid (40 + i) (show 40 + i < 196712 by omega)
  simpa [Call.buffers,address,word,BitVec.ofNat_add,← BitVec.add_assoc] using h

theorem retained (e : Boundary c p s) (fx : Delta p c.edits m t) (i : Nat) (hi : i+8 ≤ 80) :
    loadWord p t (c.frame+word i) = loadWord p m (c.frame+word i) :=
  Delta.read e fx (fun _ h => .inr h) (fun _ a => .inl (framePart e hi a))
    (fun _ a => e.reserved _ (framePart e hi a))

theorem spillRead32 (e : Boundary c p s) (fx : Delta p c.edits (spilled c p cur n cell m) t) :
    loadWord p t (c.frame+32) = (word n) := by
  have h := retained e fx 32 (by decide)
  unfold spilled at h
  have h := h.trans (readLater e _ 32 48 (by decide) (by decide) (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) : c.writable (c.frame+48)) _)
  have h := h.trans (readLater e _ 32 40 (by decide) (by decide) (.inl (.inr (.inr (.inr (.inr (.inl rfl))))) : c.writable (c.frame+40)) _)
  exact h.trans (latest e _ (.inl (.inr (.inr (.inr (.inl rfl)))) : c.writable (c.frame+32)) _)

theorem spillRead40 (e : Boundary c p s) (fx : Delta p c.edits (spilled c p cur n cell m) t) :
    loadWord p t (c.frame+40) = cur := by
  have h := retained e fx 40 (by decide)
  unfold spilled at h
  have h := h.trans (readLater e _ 40 48 (by decide) (by decide) (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) : c.writable (c.frame+48)) _)
  exact h.trans (latest e _ (.inl (.inr (.inr (.inr (.inr (.inl rfl))))) : c.writable (c.frame+40)) _)

theorem spillRead48 (e : Boundary c p s) (fx : Delta p c.edits (spilled c p cur n cell m) t) :
    loadWord p t (c.frame+48) = cell := by
  have h := retained e fx 48 (by decide)
  unfold spilled at h
  exact h.trans (latest e _ (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) : c.writable (c.frame+48)) _)


end Libp2p.GSIDontWant.RISCV64
