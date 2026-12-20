import Proofs.RpcPartialX86_64DecodeField
import Models.RpcPartialX86_64Loop
import Proofs.RpcPartialX86_64Read
import Proofs.RpcPartialX86_64Branch0
import Proofs.RpcPartialMove

namespace Libp2p.RpcPartial.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}

theorem workspace (e : Boundary rights c s) : Workspace c.a c.frame := by
  intro k lo hi al x hx
  exact e.stackApart x (e.slot _ ⟨k,by omega,hi,al,rfl⟩ _ hx)

theorem prepare (e : Boundary rights c s) (h : At c s t (c.base+183))
    (safe : Untouched c.a (view s.mem) (view t.mem))
    (slots : Contents c.a.q c.frame (view t.mem) pos f) :
    ∃ u, Segment rights c.base t (prepareEvents c) u ∧ Held c s u ∧
      NextFieldSite c (c.a.chunk pos) u ∧ Untouched c.a (view s.mem) (view u.mem) ∧
      Contents c.a.q c.frame (view u.mem) pos f ∧
      (view u.mem).read64 c.io = word (current c.a.q pos).offset ∧
      (view u.mem).read64 (c.io+8) = word (c.a.q.bytes.length-pos) := by
  obtain ⟨v,rv,hv,mv,src,io⟩ := fieldArgs e h slots.offset slots.remain
  obtain ⟨u,ru,hu,site,rest,beyond⟩ := toNextField e hv src io
  have safe' : Untouched c.a (view s.mem) (view v.mem) := by
    rw [mv]
    exact (safe.trans ((workspace e).write _ 144 (by decide) (by decide) (by decide) _)).trans
      ((workspace e).write _ 152 (by decide) (by decide) (by decide) _)
  refine ⟨u,rv.append ru,hu,site,safe'.trans rest,?_,?_,?_⟩
  · have previous : Contents c.a.q c.frame (view v.mem) pos f := by
      rw [mv]
      exact (slots.work 144 (by decide) (by decide) _).work 152 (by decide) (by decide) _
    apply previous.congr
    intro j lo hi al
    exact shield e beyond j ⟨j,by omega,by omega,al,rfl⟩ (by omega)
  · refine (shield e beyond 144 ⟨144,by decide,by decide,by decide,rfl⟩ (by decide)).trans ?_
    change (view v.mem).read64 (c.frame+144) = _
    rw [mv,readAt _ c.frame 152 144 _ (by decide) (by decide) (by decide),RandomBlock.store_load,cursorOffset]
  · rw [Call.io,BitVec.add_assoc,show (144:Word)+8 = 152 from rfl]
    refine (shield e beyond 152 ⟨152,by decide,by decide,by decide,rfl⟩ (by decide)).trans ?_
    change (view v.mem).read64 (c.frame+152) = _
    rw [mv,RandomBlock.store_load]

theorem inspectField (e : Boundary rights c s) {r : PbNext.Response}
    (h : At c s t (c.base+238)) (ans : ResponseAt c.frame (view t.mem) r) :
    ∃ u, Segment rights c.base t (testEvents c r) u ∧
      At c s u (if r.found = 0 then c.base+436
        else if r.found = 1 then c.base+266 else c.base+994) ∧
      (view u.mem) = (view t.mem) := by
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

end Libp2p.RpcPartial.X86_64
