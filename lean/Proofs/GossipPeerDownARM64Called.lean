import Proofs.GossipPeerDownARM64Nested
namespace Libp2p.GossipPeerDown.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)
open PeerEvict.ARM64 (Stable)
open MeshRemove.ARM64 (thenWrite widen unchanged)
variable {c : Call} {s t u : State} {m n : Memory} {x y : Word}
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000


variable {cell topic count : Word} {row : Row}

theorem inputKept (e : Boundary c s) (h : Stable c.owned s.mem m)
    (inp : c.a.input x) : peek m x = peek s.mem x := by
  apply MeshRemove.ARM64.kept (x:=x) h
  rintro b ⟨j,hj⟩ hb
  have hit := e.geometry.withinInput _ inp b ⟨j.val,j.isLt,hj⟩
  rcases hb with stack|⟨y,w,byte⟩
  · exact (e.stackApart b stack).2 hit
  · exact e.geometry.privateState b (e.geometry.withinState y (changeData w) b byte) hit

theorem called (e : Boundary c s) (h : At c s t (c.base+84))
    (slots : Slots c s t.mem cell topic count)
    (cellAt : ptr t = cell) (topicAt : arg t = topic) (occ : c.a.atRow cell topic row)
    (fields : Fields c.a (peek t.mem) cell topic row) (on : active row) (yes : joined row) :
    ∃ a b, Segment c.base t (prepareLeave c) a ∧
      MeshRemove.ARM64.Execution (c.base+7904) a b row.leave ∧
      At c s b (c.base+96) ∧ Slots c s b.mem cell topic count ∧
      agrees c.a (peek b.mem) (removed .arm64 cell topic row (peek t.mem)) ∧
      b.fpsr = ScoreMeshLeave.ARM64.finalFlags t.fpsr row.leave.departure ∧
      ptr a = cell ∧ arg a = topic ∧ a.readReg64 .x2 = c.a.time ∧
      a.readReg64 .x3 = c.a.scoring ∧ a.sp = c.frame := by
  obtain ⟨a,pre,ready,mem,fp,cp,tp,time,cfg,lr⟩ := callMesh e h slots cellAt topicAt
  have valid := ((e.geometry.valid _ _ _ occ).2.2 on).1 yes
  have buffers := e.geometry.layout _ _ _ occ
  have held := ready.toHeld
  have ip := ready.ipAt
  have sp := ready.stack
  have input : Fields c.a (peek a.mem) cell topic row := mem.symm ▸ fields
  have entry := e.meshEnvironment a cell topic row occ (same held.stable) ip held.live sp lr
    cp tp time cfg valid buffers input.mesh
  obtain ⟨b,run,abi,_,result,flags,_⟩ := MeshRemove.ARM64.verified entry
  obtain ⟨chg,view⟩ := childResult e occ cp tp sp result
  have stable := thenWrite held.stable (widen chg (changedOwned e))
  have post : Slots c s b.mem cell topic count := by
    rw [← mem] at slots
    exact slotFrame e chg slots
  obtain ⟨back,stk,live,state,regs,vec⟩ := abi
  have next : At c s b (c.base+96) :=
    ⟨⟨live.trans held.live,stable,state.trans held.state,
      fun i hi p q => (regs i hi).trans (held.regs i hi p q),
      fun i p q => (vec i p q).trans (held.vectors i p q)⟩,back.trans lr,stk.trans sp⟩
  refine ⟨a,b,pre,run,next,post,?_,?_,cp,tp,time,cfg,sp⟩
  · rw [removed,if_pos yes]
    rw [mem] at view
    exact view
  · unfold MeshRemove.ARM64.FlagsResult at flags
    rw [flags,fp]

end Libp2p.GossipPeerDown.ARM64
