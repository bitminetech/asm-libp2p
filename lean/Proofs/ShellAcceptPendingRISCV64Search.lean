import Proofs.ShellAcceptPendingRISCV64Test
import Proofs.ShellAcceptPendingRISCV64Advance
import Proofs.ShellAcceptPendingRISCV64Full
import Proofs.ShellAcceptPendingRISCV64Init
import Proofs.ShellAcceptPendingRISCV64Start
namespace Libp2p.ShellAcceptPending.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

structure Cursor (state : Args) (t : Machine) : Prop where
  sp : t.regs.get? .x2 = some state.frame
  ctx : t.regs.get? .x9 = some state.ctx
  events : t.regs.get? .x18 = some state.events
  listener : t.regs.get? .x19 = some state.request.listener

structure Chosen (state : Args) (j : Nat) (t : Machine)  : Prop extends Cursor state t where
  slot : t.regs.get? .x20 = some (state.slot j)
  dest : t.regs.get? .x21 = some (state.events+word state.request.cursor)

def Located (p : Placement) (s : Machine) (base : Address) (state : Args) (t : Machine) :
    Option Nat → Prop
  | none => Live p s base t 64 ∧ t.regs.get? .x2 = some state.frame
  | some j => Live p s base t 29 ∧ Chosen state j t

theorem findSlot (b : Boundary p s base state stop) (j n : Nat) (bound : j+n ≤ 16)
    (l : Live p s base t (if n = 0 then 28 else 22))
    (c : Chosen state j t) (count : t.regs.get? .x22 = some (word n))
    (same : Same (Temp p state) s t) :
    ∃ u, Prefix p base stop state t (scanTrace base state j n) u ∧
      Located p s base state u (first state.request j n) ∧ u.mem = t.mem := by
  induction n generalizing t j with
  | zero =>
    obtain ⟨u,run,ul,sp,mem⟩ := doFull b l c.sp
    exact ⟨u,run,⟨ul,sp⟩,mem⟩
  | succ n ih =>
    have hj : j < 16 := by omega
    have rd : readAt p t (state.slot j) = state.request.slots j := by
      apply Eq.trans _ (b.slotRead j hj)
      simpa [Args.slot,word,BitVec.ofNat_add,BitVec.add_assoc] using
        same.entryWord b (136+8*j) (by unfold Args.extent;omega)
    obtain ⟨v,test,vl,sp,ct,ev,fd,sl,de,num,value,minus,vm⟩ :=
      doTest b l hj c.sp c.ctx c.events c.listener c.slot c.dest count rd
    change v.regs.get? .x6 = some ShellAcceptOne.invalid at minus
    have br := branch24 b vl value minus
    rw [scanTrace,first]
    by_cases free : state.request.slots j = ShellAcceptOne.invalid
    · rw [if_pos free,if_pos free,List.append_nil]
      rw [if_pos free] at br
      refine ⟨_,test.append br,⟨vl.jumped,⟨⟨?_,?_,?_,?_⟩,?_,?_⟩⟩,vm⟩
      all_goals rw [reg_jumped _ _ _ _ _ (by decide) (by decide)]; assumption
    rw [if_neg free,if_neg free]
    rw [if_neg free] at br
    have fall : Live p s base (fallthrough base 24 v) 25 := vl.fallen rfl
    have cur : Chosen state j (fallthrough base 24 v) := by
      refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
      all_goals rw [reg_fallen _ _ _ _ (by decide) (by decide)]; assumption
    obtain ⟨w,adv,wl,ws,wc,we,wf,slot,ptr,cnt,wm⟩ :=
      doAdvance b fall cur.sp cur.ctx cur.events cur.listener cur.slot cur.dest
        ((reg_fallen _ _ _ _ (by decide) (by decide)).trans num)
    have inc : state.slot j + 8#64 = state.slot (j+1) := by
      simp [Args.slot,Nat.mul_add,word,BitVec.ofNat_add,BitVec.add_assoc]
    have dec : word (n+1) + 18446744073709551615#64 = word n := by
      rw [word,BitVec.ofNat_add,BitVec.add_assoc]; simp [word]
    rw [inc] at slot
    rw [dec] at cnt
    have step := branch27 b wl cnt
    have eq : word n ≠ 0#64 ↔ ¬ n = 0 := by
      simp only [ne_eq,← BitVec.toNat_inj,word,BitVec.toNat_ofNat];omega
    let next := if word n ≠ 0#64 then jumpAdvanced base 27 w (sitePC base 22) else fallthrough base 27 w
    have nextLive : Live p s base next (if n = 0 then 28 else 22) := by
      unfold next
      split
      · rename_i h;rw [if_neg (eq.mp h)]; exact wl.jumped
      · rename_i h;rw [if_pos (Classical.byContradiction fun nz => h (eq.mpr nz))];exact wl.fallen rfl
    have pos : Chosen state (j+1) next ∧ next.regs.get? .x22 = some (word n) := by
      unfold next
      split <;> refine ⟨⟨⟨?_,?_,?_,?_⟩,?_,?_⟩,?_⟩
      all_goals first | rw [reg_jumped _ _ _ _ _ (by decide) (by decide)];assumption
                      | rw [reg_fallen _ _ _ _ (by decide) (by decide)];assumption
    have sameMem : next.mem = t.mem := by unfold next; split <;> exact wm.trans vm
    obtain ⟨y,tail,endAt,ym⟩ := ih (j+1) (by omega) nextLive pos.1 pos.2 (same.congr sameMem)
    exact ⟨y,(test.append br).append ((adv.append step).append tail),endAt,ym.trans sameMem⟩

end Libp2p.ShellAcceptPending.RISCV64
