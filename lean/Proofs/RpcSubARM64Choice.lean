import Proofs.RpcSubARM64Search
import Proofs.RpcSubARM64Branch4
import Proofs.RpcSubARM64Stage
import Models.RpcSubARM64Choice
import Proofs.RpcSubFree

namespace Libp2p.RpcSub.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}


def Chosen (c : Call) (s t : State) : Option Nat → Prop
  | none => At c s t (c.base+952)
  | some j => At c s t (c.base+512) ∧ t.readReg64 .x4 = word j

theorem vacantRow (e : Boundary c s) (ix : Nat) (es : List TopicFind.Entry)
    (fit : ix + es.length ≤ c.a.q.entries.length)
    (rows : TopicFind.TableAt t.mem.read64 t.mem.read8 (c.a.topic ix) es)
    (h : At c s t (c.base+476)) (row : t.readReg64 .x4 = word ix)
    (addr : t.readReg64 .x5 = c.a.topic ix) (left : t.readReg64 .x6 = word es.length) :
    ∃ u, Segment c.base t (vacancyEvents c ix es) u ∧ u.mem = t.mem ∧
      Chosen c s u (TopicGet.free ix es) := by
  induction es generalizing t ix with
  | nil =>
    obtain ⟨u,ru,hu,mu⟩ := fullYes e h left rfl
    exact ⟨u,ru,mu,hu⟩
  | cons x xs ih =>
    rw [List.length_cons] at fit left
    rw [TopicFind.TableAt] at rows
    have limit := e.geometry.limit
    have nz : word (xs.length+1) ≠ 0 := by
      intro eq
      have bad := congrArg BitVec.toNat eq
      rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),show (0 : Word).toNat = 0 by decide] at bad
      omega
    obtain ⟨a,ra,ha,ma,a4,a5,a6⟩ := fullNo e h left nz
    rw [← ma] at rows
    obtain ⟨b,rb,hb,mb,b4,b5,b6,used⟩ := checkRow e ix ha (a4.trans row)
      (a5.trans addr) (a6.trans left) (e.geometry.row (by omega)) rows.2.1
    rw [TopicGet.free,vacancyEvents]
    split
    · rename_i busy
      obtain ⟨d,rd,hd,md,d4,d5,d6⟩ := vacantNo e hb used (by simp [busy])
      obtain ⟨g,rg,hg,mg,g4,g5,g6⟩ := advanceRow e hd (d4.trans b4) (d5.trans b5) (d6.trans b6)
      obtain ⟨k,rk,hk,mk,k4,k5,k6⟩ := nextSlotYes e hg
      have next := rows.2.2.2
      rw [show 456#64 = (456 : Word) from rfl,← Args.nextTopic,← mb,← md,← mg,← mk] at next
      obtain ⟨u,ru,mu,hu⟩ := ih (ix+1) (by omega) next hk
        (by simpa [word,BitVec.ofNat_add] using k4.trans g4)
        (by rw [Args.nextTopic];exact k5.trans g5)
        (by simpa [word,BitVec.ofNat_add,BitVec.sub_eq_add_neg,BitVec.add_assoc] using k6.trans g6)
      refine ⟨u,?_,by rw [mu,mk,mg,md,mb,ma],hu⟩
      simpa only [if_pos busy] using ((ra.append rb).append rd).append ((rg.append rk).append ru)
    · rename_i free
      obtain ⟨u,ru,hu,mu,u4⟩ := vacantYes e hb used (by simp [free])
      refine ⟨u,?_,by rw [mu,mb,ma],hu,u4.trans b4⟩
      simpa only [if_neg free,List.append_nil] using (ra.append rb).append ru

theorem choice (e : Boundary c s) (h : At c s t (c.base+432)) (safe : Untouched c.a s.mem t.mem) (data : Contents c.a.q c.frame t.mem pos f)
    (idx : t.mem.read64 (c.frame+464) = index c.a.q f) :
    ∃ u, Segment c.base t (choiceEvents c f) u ∧ u.mem = t.mem ∧ Chosen c s u (choose c.a.q f) := by
  obtain ⟨a,ra,ha,ma,j⟩ := getIndex e h idx
  by_cases miss : index c.a.q f = -1
  case neg =>
    obtain ⟨u,ru,hu,mu,found⟩ := foundYes e ha j miss
    rw [choiceEvents,if_neg miss,List.append_nil,choose,if_neg miss]
    refine ⟨u,ra.append ru,mu.trans ma,?_⟩
    rw [Chosen]
    refine ⟨hu,?_⟩
    simpa [word] using found.trans j
  obtain ⟨b,rb,hb,mb⟩ := foundNo e ha j miss
  rw [← ma,← mb] at data safe
  obtain ⟨d,rd,hd,md,arg⟩ := getSubscription e hb data.sub
  rw [choiceEvents,if_pos miss,choose,if_pos miss]
  by_cases cancel : f.subscribe = 0
  · obtain ⟨u,ru,hu,mu⟩ := missingYes e hd arg cancel
    simp only [if_pos cancel,List.append_nil]
    exact ⟨u,(ra.append rb).append (rd.append ru),by rw [mu,md,mb,ma],hu⟩
  obtain ⟨k,rk,hk,mk⟩ := missingNo e hd arg cancel
  rw [← md,← mk] at safe
  have original := initialData e
  have table := e.geometry.atHeader 1344 (by decide)
  have entries := e.geometry.atHeader 1352 (by decide)
  obtain ⟨v,rv,hv,mv,v4,v5,v6⟩ := freeArgs e hk table ((safe.wordAt table).trans original.table)
    entries ((safe.wordAt entries).trans original.entries)
  have rows := keepRows e.geometry.rows original.rows
    ((safe.buffer (p:=c.a.state) (n:=c.a.extent) (by simp [Args.buffers])).part e.geometry.table)
  rw [← mv] at rows
  obtain ⟨u,ru,mu,hu⟩ := vacantRow e 0 _ (by simp) rows hv v4
    (by simpa [Args.topic,BitVec.add_comm] using v5) v6
  simp only [if_neg cancel]
  exact ⟨u,(ra.append rb).append ((rd.append rk).append (rv.append ru)),by rw [mu,mv,mk,md,mb,ma],hu⟩

end Libp2p.RpcSub.ARM64
