import Requirements.ConnNewRISCV64Equal
import Proofs.ConnNewRISCV64Finish
import Proofs.ConnNewRISCV64Restore
noncomputable section
namespace Libp2p.ConnNew.RISCV64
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




private theorem fetch_injective {x y : Encoding} (same : Encoding.fetchResult x = Encoding.fetchResult y) :
    x = y := by
  cases x <;> cases y <;> simp_all [Encoding.fetchResult]

theorem segment_unique {base stop : Address} {s t u : Machine} {xs ys : List Observation}
    (h : Segment base stop s xs t) (g : Segment base stop s ys u) (len : xs.length = ys.length) : t = u := by
  induction h generalizing u ys with
  | done => cases g <;> simp_all
  | next site beforeReturn member pc fetched decoded retired tail ih =>
    cases g with
    | done => simp at len
    | next alternate _ _ _ fetched' decoded' retired' tail' =>
      have sameEncoding : site.encoding = alternate.encoding := by
        apply fetch_injective
        exact (EStateM.Result.ok.inj (fetched.symm.trans fetched')).1
      rw [sameEncoding] at decoded retired
      have sameInstr := (EStateM.Result.ok.inj (decoded.symm.trans decoded')).1
      rw [sameInstr] at retired
      have sameState := (EStateM.Result.ok.inj (retired.symm.trans retired')).2
      cases sameState
      exact ih tail' (Nat.succ.inj len)




theorem heapUnique (h : HeapRun c p s t) (g : HeapRun c p s u) : t = u := by
  unfold HeapRun at h g
  split at h
  next a =>
    rw [if_pos a] at g
    obtain ⟨_,_,i,entry,j,k⟩ := h
    obtain ⟨_,_,i',_,j',k'⟩ := g
    cases segment_unique i i' rfl
    cases HeapAlloc.RISCV64.segment_unique j j' rfl
    exact segment_unique k k' rfl
  next a => rw [if_neg a] at g; exact h.symm.trans g

theorem lookupEnd (e : Entry c p s) (h : Lookup c s t) :
    (lookupTrace c).length ≤ 11*c.q.table.heads.length + 1270 ∧
    ∀ v, Lookup c s v → v = t := by
  obtain ⟨_,_,lim,det,_⟩ := AllocSlot.RISCV64.equal.termination _ _ _ _ _ _ _ _ e
  exact ⟨lim,fun v g => (det _ _ g).1.trans (det _ _ h).1.symm⟩

theorem pubUnique {v : Machine}
    (a : if offset c.q = 0 then v = t else SegmentAt c v (publishPath c) t)
    (d : if offset c.q = 0 then v = u else SegmentAt c v (publishPath c) u) : t = u := by
  split at a
  next h => rw [if_pos h] at d; exact a.symm.trans d
  next h => rw [if_neg h] at d; exact segment_unique a d rfl

theorem unique (h : Run c p s t) (g : Run c p s u) : t = u := by
  obtain ⟨_,_,_,_,_,i,entry,j,k,l,m,n⟩ := h
  obtain ⟨_,_,_,_,_,i',_,j',k',l',m',n'⟩ := g
  cases segment_unique i i' rfl
  cases (lookupEnd entry j').2 _ j
  cases segment_unique k k' rfl
  cases heapUnique l l'
  cases pubUnique m m'
  exact segment_unique n n' rfl

theorem verified (e : Boundary c p s) :
    ∃ t, Run c p s t ∧ Stable p s t ∧ t.regs.get? .PC = some c.caller ∧
      t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller ∧
      t.regs.get? .x10 = some 0#64 ∧ Matches c p s t ∧ Footprint c p s t := by
  obtain ⟨x,y,init,entry,app,live,me,sp⟩ := lookup e
  obtain ⟨z,sel,v,w,heap,pub,ready,out,stack,d⟩ := select e live me sp
  obtain ⟨t,ret,h,pc,rsp,ra,status,mem⟩ := restore e ready stack d
  exact ⟨t,⟨x,y,z,v,w,init,entry,app,sel,heap,pub,ret⟩,h,pc,rsp,ra,status,
    mem.trans out,(ownedChange e d).same mem⟩

end Libp2p.ConnNew.RISCV64
