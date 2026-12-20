import Proofs.RpcPartialRISCV64DecodeField
import Models.RpcPartialRISCV64Loop
import Proofs.RpcPartialRISCV64Read
import Proofs.RpcPartialRISCV64Branch0
import Proofs.RpcPartialMove
noncomputable section

namespace Libp2p.RpcPartial.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}

theorem workspace (e : Boundary c p s) : Workspace c.a c.frame := by
  intro k lo hi al x hx
  exact e.stackApart x (e.slot _ ⟨k,by omega,hi,al,rfl⟩ _ hx)

theorem prepare (e : Boundary c p s) (h : At c p s t (c.base+144))
    (safe : Untouched c.a (view p s) (view p t))
    (slots : Contents c.a.q c.frame (view p t) pos f) :
    ∃ u, Segment c.base c.caller t (prepareEvents c) u ∧ Held c p s u ∧
      NextFieldSite c (c.a.chunk pos) u ∧ Untouched c.a (view p s) (view p u) ∧
      Contents c.a.q c.frame (view p u) pos f ∧
      (view p u).read64 c.io = word (current c.a.q pos).offset ∧
      (view p u).read64 (c.io+8) = word (c.a.q.bytes.length-pos) := by
  obtain ⟨v,rv,hv,mv,src,io⟩ := fieldArgs e h slots.offset slots.remain
  obtain ⟨u,ru,hu,site,rest,beyond⟩ := toNextField e hv src io
  have safe' : Untouched c.a (view p s) (view p v) := by
    rw [mv]
    exact (safe.trans ((workspace e).write _ 144 (by decide) (by decide) (by decide) _)).trans
      ((workspace e).write _ 152 (by decide) (by decide) (by decide) _)
  refine ⟨u,rv.append ru,hu,site,safe'.trans rest,?_,?_,?_⟩
  · have previous : Contents c.a.q c.frame (view p v) pos f := by
      rw [mv]
      exact (slots.work 144 (by decide) (by decide) _).work 152 (by decide) (by decide) _
    apply previous.congr
    intro j lo hi al
    exact shield e beyond j ⟨j,by omega,by omega,al,rfl⟩ (by omega)
  · refine (shield e beyond 144 ⟨144,by decide,by decide,by decide,rfl⟩ (by decide)).trans ?_
    change (view p v).read64 (c.frame+144) = _
    rw [mv,readAt _ c.frame 152 144 _ (by decide) (by decide) (by decide),RandomBlock.store_load,cursorOffset]
  · rw [Call.io,BitVec.add_assoc,show (144:Word)+8 = 152 from rfl]
    refine (shield e beyond 152 ⟨152,by decide,by decide,by decide,rfl⟩ (by decide)).trans ?_
    change (view p v).read64 (c.frame+152) = _
    rw [mv,RandomBlock.store_load]

theorem inspectField (e : Boundary c p s) {r : PbNext.Response}
    (h : At c p s t (c.base+184)) (ans : ResponseAt c.frame (view p t) r) :
    ∃ u, Segment c.base c.caller t (testEvents c r) u ∧
      At c p s u (if r.found = 0 then c.base+336
        else if r.found = 1 then c.base+200 else c.base+752) ∧
      (view p u) = (view p t) := by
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

end Libp2p.RpcPartial.RISCV64
