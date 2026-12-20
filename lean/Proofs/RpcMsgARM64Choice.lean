import Proofs.RpcMsgARM64Search
import Proofs.RpcMsgARM64Branch5
import Proofs.RpcMsgARM64Start
import Models.RpcMsgARM64Choice
import Proofs.RpcMsgFree

namespace Libp2p.RpcMsg.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}


def Chosen (c : Call) (s t : State) : Option (Nat × Word) → Prop
  | none => At c s t (c.base+996)
  | some (j,w) => At c s t (c.base+584) ∧ t.readReg64 .x4 = word j ∧
    t.readReg64 .x5 = c.a.state+slot c.a.q j ∧ t.readReg64 .x7 = w

theorem vacantRow (e : Boundary c s) (ix : Nat) (es : List Word)
    (fit : ix + es.length ≤ c.a.q.heads.length)
    (rows : ∀ j (hj : j < es.length), t.mem.read64 (c.a.state+slot c.a.q (ix+j)) = es[j])
    (h : At c s t (c.base+540)) (row : t.readReg64 .x4 = word ix)
    (addr : t.readReg64 .x5 = c.a.state+slot c.a.q ix) (left : t.readReg64 .x6 = word es.length) :
    ∃ u, Segment c.base t (vacancyEvents c ix es) u ∧ u.mem = t.mem ∧
      Chosen c s u (free ix es) := by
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
    have head : a.mem.read64 (c.a.state+slot c.a.q ix) = x := by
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
          k.mem.read64 (c.a.state+slot c.a.q (ix+1+j)) = xs[j] := by
        rw [mk,mg,md,mb,ma,show ix+1+j = ix+(j+1) by omega]
        exact rows (j+1) (by simpa using hj)
      obtain ⟨u,ru,mu,hu⟩ := ih (ix+1) (by omega) next hk
        (by simpa [word,BitVec.ofNat_add] using k4.trans g4)
        (by rw [nextSlot];exact k5.trans g5)
        (by simpa [word,BitVec.ofNat_add,BitVec.sub_eq_add_neg,BitVec.add_assoc] using k6.trans g6)
      refine ⟨u,?_,by rw [mu,mk,mg,md,mb,ma],hu⟩
      simpa only [if_neg busy] using ((ra.append rb).append rd).append ((rg.append rk).append ru)

theorem choice (e : Boundary c s) (h : At c s t (c.base+524)) (state : t.readReg64 .x0 = c.a.state) (safe : Untouched c.a s.mem t.mem) :
    ∃ u, Segment c.base t (choiceEvents c) u ∧ u.mem = t.mem ∧
      Chosen c s u (free 0 c.a.q.heads) := by
  have ptr := e.geometry.atHeader 1424 (by decide)
  have n := e.geometry.atHeader 1432 (by decide)
  obtain ⟨a,ra,ha,ma,a4,a5,a6⟩ := freeArgs e h state ptr
    ((safe.wordAt ptr).trans (initialData e).pending) n ((safe.wordAt n).trans (initialData e).countPending)
  have rows (j : Nat) (hj : j < c.a.q.heads.length) :
      a.mem.read64 (c.a.state+slot c.a.q (0+j)) = c.a.q.heads[j] := by
    rw [ma,Nat.zero_add]
    exact (safe.wordAt (e.geometry.row hj)).trans ((initialData e).heads j hj)
  obtain ⟨u,ru,mu,out⟩ := vacantRow e 0 c.a.q.heads (by simp) rows ha a4
    (by simpa [slot,BitVec.add_comm] using a5) a6
  exact ⟨_,ra.append ru,mu.trans ma,out⟩

end Libp2p.RpcMsg.ARM64
