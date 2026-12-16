import Requirements.OnStreamWriteRISCV64Equal
import Proofs.OnStreamWriteRISCV64Verify
noncomputable section
namespace Libp2p.OnStreamWrite.RISCV64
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


attribute [local instance] AppStream.RISCV64.fixedPlacement AppStream.RISCV64.fixedStream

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




theorem queueUnique (h : QueueRun c p s t) (g : QueueRun c p s u) : t = u := by
  unfold QueueRun at h g
  split at h
  next a =>
    rw [if_pos a] at g
    obtain ⟨_,_,i,_,j,k⟩ := h
    obtain ⟨_,_,i',_,j',k'⟩ := g
    cases segment_unique i i' rfl
    cases StreamQueue.RISCV64.unique j j'
    exact segment_unique k k' rfl
  next a => rw [if_neg a] at g; exact h.symm.trans g

theorem abortUnique (h : AbortRun c p s t) (g : AbortRun c p s u) : t = u := by
  unfold AbortRun at h g
  split at h
  next a =>
    rw [if_pos a] at g
    obtain ⟨_,i,_,j⟩ := h
    obtain ⟨_,i',_,j'⟩ := g
    cases segment_unique i i' rfl
    exact StreamAbort.RISCV64.unique j j'
  next a => rw [if_neg a] at g; exact h.symm.trans g

theorem unique (h : Run c p s t) (g : Run c p s u) : t = u := by
  obtain ⟨_,_,_,_,_,i,_,j,k,l,m,n⟩ := h
  obtain ⟨_,_,_,_,_,i',_,j',k',l',m',n'⟩ := g
  cases segment_unique i i' rfl
  cases AppStream.RISCV64.Retires.unique j j'
  cases segment_unique k k' rfl
  cases queueUnique l l'
  cases abortUnique m m'
  exact segment_unique n n' rfl

theorem verified (e : Boundary c p s) :
    ∃ t, Run c p s t ∧ Stable p s t ∧ t.regs.get? .PC = some c.caller ∧
      t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller ∧
      t.regs.get? .x10 = some 0#64 ∧ Matches c p s t ∧ Footprint c p s t := by
  obtain ⟨x,y,init,entry,app,live,sp,check,_⟩ := lookup e
  obtain ⟨z,sel,v,w,queue,abortRun,ready,out,stack,d⟩ := select e check live sp
  obtain ⟨t,ret,h,pc,rsp,ra,status,mem⟩ := restore e ready stack d
  exact ⟨t,⟨x,y,z,v,w,init,entry,app,sel,queue,abortRun,ret⟩,h,pc,rsp,ra,status,
    ⟨x,y,init,entry,app,check,mem.trans out⟩,(ownedChange e d).same mem⟩

theorem queueEntry (run : Run c p s t) (a : Active c.q ∧ Fits c.q) :
    ∃ x, StreamQueue.RISCV64.Boundary c.enqueue p x := by
  obtain ⟨_,_,_,_,_,_,_,_,_,h,_⟩ := run
  rw [QueueRun,if_pos a] at h
  obtain ⟨x,_,_,e,_⟩ := h
  exact ⟨x,e⟩

theorem abortFacts (run : Run c p s t) (a : Reject c.q) :
    StreamAbort.RISCV64.Safe c.abort ∧
    (StreamAbort.RISCV64.events c.abort).length ≤ 53 + 942*c.q.abort.reset.nodes.length := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,h,_⟩ := run
  rw [AbortRun,if_pos a] at h
  obtain ⟨_,_,e,sub⟩ := h
  obtain ⟨_,_,_,_,_,_,_,_,_,safe⟩ := StreamAbort.RISCV64.verified e
  exact ⟨safe,StreamAbort.RISCV64.bound sub⟩

end Libp2p.OnStreamWrite.RISCV64
