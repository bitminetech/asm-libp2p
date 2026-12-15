import Proofs.OnStreamResetRISCV64Frame
noncomputable section
namespace Libp2p.OnStreamReset.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



open OnStreamClose (inTable hit route header flags kind visible live matchesGeneration app slot record)
open Slot (low32 high32)

private theorem fetch_injective {x y : Encoding} (same : Encoding.fetchResult x = Encoding.fetchResult y) :
    x = y := by
  cases x <;> cases y <;> simp_all [Encoding.fetchResult]

private theorem segment_unique {base stop : Address} {s t u : Machine} {xs ys : List Observation}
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



theorem unique (h : Run c p s t) (g : Run c p s u) : t = u := by
  obtain ⟨x,y,a,b,l⟩ := h
  obtain ⟨x',y',a',b',l'⟩ := g
  cases segment_unique a a' rfl
  cases segment_unique b b' rfl
  by_cases hit : found c.q
  · rw [if_pos hit] at l l'
    obtain ⟨w,v,i,_,j,k⟩ := l
    obtain ⟨w',v',i',_,j',k'⟩ := l'
    cases segment_unique i i' rfl
    cases StreamReset.RISCV64.unique j j'
    exact segment_unique k k' rfl
  rw [if_neg hit] at l l'
  exact segment_unique l l' rfl

theorem bound (run : Run c p s t) : (events c).length ≤ 51 + 942*c.q.reset.nodes.length := by
  have first : (probe c).length ≤ 23 := by
    unfold probe route
    repeat' split
    all_goals simp
  obtain ⟨_,_,_,_,l⟩ := run
  simp only [events,List.length_append,show (entry c).length = 2 from rfl,show (resume c).length = 4 from rfl]
  split
  · rename_i h
    rw [if_pos h] at l
    obtain ⟨_,_,_,_,child,_⟩ := l
    have lim : (StreamReset.RISCV64.events c.child).length ≤ 19 + 942*c.q.reset.nodes.length :=
      StreamReset.RISCV64.bound child
    rw [List.length_append,show (send c).length = 3 from rfl]
    omega
  simp only [List.length_nil]; omega

end Libp2p.OnStreamReset.RISCV64
