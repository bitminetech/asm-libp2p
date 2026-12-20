import Proofs.RpcPartialARM64DecodeField
import Models.RpcPartialARM64Loop
import Proofs.RpcPartialARM64Read
import Proofs.RpcPartialARM64Branch0
import Proofs.RpcPartialMove

namespace Libp2p.RpcPartial.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}

theorem workspace (e : Boundary c s) : Workspace c.a c.frame := by
  intro k lo hi al x hx
  exact e.stackApart x (e.slot _ ⟨k,by omega,hi,al,rfl⟩ _ hx)

theorem prepare (e : Boundary c s) (h : At c s t (c.base+152))
    (safe : Untouched c.a s.mem t.mem)
    (slots : Contents c.a.q c.frame t.mem pos f) :
    ∃ u, Segment c.base t (prepareEvents c) u ∧ Held c s u ∧
      NextFieldSite c (c.a.chunk pos) u ∧ Untouched c.a s.mem u.mem ∧
      Contents c.a.q c.frame u.mem pos f ∧
      u.mem.read64 c.io = word (current c.a.q pos).offset ∧
      u.mem.read64 (c.io+8) = word (c.a.q.bytes.length-pos) := by
  obtain ⟨v,rv,hv,mv,src,io⟩ := fieldArgs e h slots.offset slots.remain
  obtain ⟨u,ru,hu,site,rest,beyond⟩ := toNextField e hv src io
  have safe' : Untouched c.a s.mem v.mem := by
    rw [mv]
    exact (safe.trans ((workspace e).write _ 144 (by decide) (by decide) (by decide) _)).trans
      ((workspace e).write _ 152 (by decide) (by decide) (by decide) _)
  refine ⟨u,rv.append ru,hu,site,safe'.trans rest,?_,?_,?_⟩
  · have previous : Contents c.a.q c.frame v.mem pos f := by
      rw [mv]
      exact (slots.work 144 (by decide) (by decide) _).work 152 (by decide) (by decide) _
    apply previous.congr
    intro j lo hi al
    exact shield e beyond j ⟨j,by omega,by omega,al,rfl⟩ (by omega)
  · refine (shield e beyond 144 ⟨144,by decide,by decide,by decide,rfl⟩ (by decide)).trans ?_
    change v.mem.read64 (c.frame+144) = _
    rw [mv,readAt _ c.frame 152 144 _ (by decide) (by decide) (by decide),RandomBlock.store_load,cursorOffset]
  · rw [Call.io,BitVec.add_assoc,show (144:Word)+8 = 152 from rfl]
    refine (shield e beyond 152 ⟨152,by decide,by decide,by decide,rfl⟩ (by decide)).trans ?_
    change v.mem.read64 (c.frame+152) = _
    rw [mv,RandomBlock.store_load]

theorem inspectField (e : Boundary c s) {r : PbNext.Response}
    (h : At c s t (c.base+192)) (ans : ResponseAt c.frame t.mem r) :
    ∃ u, Segment c.base t (testEvents c r) u ∧
      At c s u (if r.found = 0 then c.base+348
        else if r.found = 1 then c.base+212 else c.base+800) ∧
      u.mem = t.mem := by
  obtain ⟨a,ra,ha,ma,flag⟩ := fieldStatus e h ans.found
  by_cases done : r.found = 0
  · obtain ⟨u,ru,hu,mu⟩ := parsedYes e ha flag done
    rw [if_pos done,testEvents,if_pos done,List.append_nil]
    exact ⟨u,ra.append ru,hu,mu.trans ma⟩
  obtain ⟨b,rb,hb,mb,flag'⟩ := parsedNo e ha flag done
  rw [if_neg done,testEvents,if_neg done]
  by_cases ok : r.found = 1
  · obtain ⟨u,ru,hu,mu⟩ := malformedNo e hb (flag'.trans flag) ok
    rw [if_pos ok]
    exact ⟨u,(ra.append rb).append ru,hu,mu.trans (mb.trans ma)⟩
  obtain ⟨u,ru,hu,mu⟩ := malformedYes e hb (flag'.trans flag) ok
  rw [if_neg ok]
  exact ⟨u,(ra.append rb).append ru,hu,mu.trans (mb.trans ma)⟩

end Libp2p.RpcPartial.ARM64
