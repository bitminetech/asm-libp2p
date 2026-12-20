import Proofs.RpcMsgRISCV64Search
import Proofs.RpcMsgRISCV64Branch5
import Proofs.RpcMsgRISCV64Start
import Models.RpcMsgRISCV64Choice
import Proofs.RpcMsgFree
noncomputable section

namespace Libp2p.RpcMsg.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}


def Chosen (c : Call) (p : Mapping) (s t : Machine) : Option (Nat × Word) → Prop
  | none => At c p s t (c.base+992)
  | some (j,w) => At c p s t (c.base+600) ∧ t.regs.get? .x14 = some (word j) ∧
    t.regs.get? .x15 = some (c.a.state+slot c.a.q j) ∧ t.regs.get? .x17 = some (w)

theorem vacantRow (e : Boundary c p s) (ix : Nat) (es : List Word)
    (fit : ix + es.length ≤ c.a.q.heads.length)
    (rows : ∀ j (hj : j < es.length), (view p t).read64 (c.a.state+slot c.a.q (ix+j)) = es[j])
    (h : At c p s t (c.base+564)) (row : t.regs.get? .x14 = some (word ix))
    (addr : t.regs.get? .x15 = some (c.a.state+slot c.a.q ix)) (left : t.regs.get? .x16 = some (word es.length)) :
    ∃ u, Segment c.base c.caller t (vacancyEvents c ix es) u ∧ (view p u) = (view p t) ∧
      Chosen c p s u (free ix es) := by
  induction es generalizing t ix with
  | nil =>
    obtain ⟨u,ru,hu,mu⟩ := fullYes e h left rfl
    exact ⟨u,ru,mu,hu⟩
  | cons x xs ih =>
    rw [List.length_cons] at fit left
    have limit := e.geometry.pendingLimit
    unfold AllocSlot.capacity at limit
    have nz : word (xs.length+1) ≠ 0 := by
      intro eq
      have bad := congrArg BitVec.toNat eq
      rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),show (0 : Word).toNat = 0 by decide] at bad
      omega
    obtain ⟨a,ra,ha,ma,a4,a5,a6⟩ := fullNo e h left nz
    have head : (view p a).read64 (c.a.state+slot c.a.q ix) = x := by
      rw [ma];exact rows 0 (by simp)
    obtain ⟨b,rb,hb,mb,used,b4,b5,b6,b7⟩ := checkRow e ix ha (a4.trans row)
      (a5.trans addr) (a6.trans left) (e.geometry.row (by omega)) head
    rw [free,vacancyEvents]
    split
    · rename_i empty
      obtain ⟨u,ru,hu,mu,u4,u5,u7⟩ := vacantYes e hb used empty
      refine ⟨u,?_,by rw [mu,mb,ma],hu,u4.trans b4,u5.trans b5,u7.trans b7⟩
      simpa only [if_pos empty,List.append_nil] using (ra.append rb).append ru
    · rename_i busy
      obtain ⟨d,rd,hd,md,d4,d5,d6⟩ := vacantNo e hb used busy
      obtain ⟨g,rg,hg,mg,g4,g5,g6⟩ := advanceRow e hd (d4.trans b4) (d5.trans b5) (d6.trans b6)
      obtain ⟨k,rk,hk,mk,k4,k5,k6⟩ := nextSlotYes e hg
      have next (j : Nat) (hj : j < xs.length) :
          (view p k).read64 (c.a.state+slot c.a.q (ix+1+j)) = xs[j] := by
        rw [mk,mg,md,mb,ma,show ix+1+j = ix+(j+1) by omega]
        exact rows (j+1) (by simpa using hj)
      obtain ⟨u,ru,mu,hu⟩ := ih (ix+1) (by omega) next hk
        (by simpa [word,BitVec.ofNat_add] using k4.trans g4)
        (by rw [nextSlot];exact k5.trans g5)
        (by simpa [word,BitVec.ofNat_add,BitVec.sub_eq_add_neg,BitVec.add_assoc] using k6.trans g6)
      refine ⟨u,?_,by rw [mu,mk,mg,md,mb,ma],hu⟩
      simpa only [if_neg busy] using ((ra.append rb).append rd).append ((rg.append rk).append ru)

theorem choice (e : Boundary c p s) (h : At c p s t (c.base+548)) (state : t.regs.get? .x10 = some (c.a.state)) (safe : Untouched c.a (view p s) (view p t)) :
    ∃ u, Segment c.base c.caller t (choiceEvents c) u ∧ (view p u) = (view p t) ∧
      Chosen c p s u (free 0 c.a.q.heads) := by
  have ptr := e.geometry.atHeader 1424 (by decide)
  have n := e.geometry.atHeader 1432 (by decide)
  obtain ⟨a,ra,ha,ma,a4,a5,a6⟩ := freeArgs e h state ptr
    ((safe.wordAt ptr).trans (initialData e).pending) n ((safe.wordAt n).trans (initialData e).countPending)
  have rows (j : Nat) (hj : j < c.a.q.heads.length) :
      (view p a).read64 (c.a.state+slot c.a.q (0+j)) = c.a.q.heads[j] := by
    rw [ma,Nat.zero_add]
    exact (safe.wordAt (e.geometry.row hj)).trans ((initialData e).heads j hj)
  obtain ⟨u,ru,mu,out⟩ := vacantRow e 0 c.a.q.heads (by simp) rows ha a4
    (by simpa [slot,BitVec.add_comm] using a5) a6
  exact ⟨_,ra.append ru,mu.trans ma,out⟩

end Libp2p.RpcMsg.RISCV64
