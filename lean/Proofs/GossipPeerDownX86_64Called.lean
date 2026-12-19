import Proofs.GossipPeerDownX86_64Nested
namespace Libp2p.GossipPeerDown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable)
open MeshRemove.X86_64 (thenWrite widen unchanged)
variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Mem} {x y : Word}
set_option maxRecDepth 18000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000


variable {cell topic count : Word} {row : Row}

theorem inputKept (e : Boundary rights c s) (h : Stable c.owned s.mem m)
    (inp : c.a.input x) : peek m x = peek s.mem x := by
  apply MeshRemove.X86_64.kept (x:=x) h
  rintro b ⟨j,hj⟩ hb
  have hit := e.geometry.withinInput _ inp b ⟨j.val,j.isLt,hj⟩
  rcases hb with stack|⟨y,w,byte⟩
  · exact (e.stackApart b stack).2 hit
  · exact e.geometry.privateState b (e.geometry.withinState y (changeData w) b byte) hit

theorem called (e : Boundary rights c s) (h : At c s t (c.base+104))
    (slots : Slots c s t.mem cell topic count)
    (cellAt : ptr t = cell) (topicAt : arg t = topic) (occ : c.a.atRow cell topic row)
    (fields : Fields c.a (peek t.mem) cell topic row) (on : active row) (yes : joined row) :
    ∃ a b, Segment rights c.base t (prepareLeave c) a ∧
      MeshRemove.X86_64.Execution rights (c.base+8896) a b row.leave ∧
      At c s b (c.base+119) ∧ Slots c s b.mem cell topic count ∧
      agrees c.a (peek b.mem) (removed .x86_64 cell topic row (peek t.mem)) ∧
      b.mxcsr = ScoreMeshLeave.X86_64.finalFlags t.mxcsr row.leave.departure ∧
      ptr a = cell ∧ arg a = topic ∧ a.regs.rdx = c.a.time ∧
      a.regs.rcx = c.a.scoring ∧ a.regs.rsp = (c.frame-8) := by
  obtain ⟨a,pre,held,ip,sp,mem,fp,cp,tp,time,cfg⟩ := callMesh e h slots cellAt topicAt
  have valid := ((e.geometry.valid _ _ _ occ).2.2 on).1 yes
  have buffers := e.geometry.layout _ _ _ occ
  have lr : ret a = c.base+119 := by
    unfold ret
    rw [sp,mem]
    exact PeerEvict.X86_64.readStored t.mem (c.frame-8) (c.base+119)
  have delta : Stable (nested c) t.mem a.mem := mem.symm ▸ callStore c t
  have data := keepData e (widen delta (nestedStack e))
  have readTime : peek a.mem c.a.time = peek t.mem c.a.time :=
    (inputKept e held.stable (.inr (.inl rfl))).trans
      (inputKept e h.stable (.inr (.inl rfl))).symm
  have input := fields.keep readTime (data _ (.inl rfl)) (fun x hx => data _ (Args.containsRow occ hx))
  have entry := e.meshEnvironment a cell topic row occ (same held.stable) ip held.live sp lr
    cp tp time cfg valid buffers input.mesh
  obtain ⟨b,run,abi,_,result,flags,_⟩ := MeshRemove.X86_64.verified entry
  obtain ⟨chg,view⟩ := childResult e occ cp tp sp result
  have stable := thenWrite held.stable (widen chg (changedOwned e))
  have post : Slots c s b.mem cell topic count := by
    exact slotFrame e (thenWrite (widen delta (fun _ => Or.inl)) chg) slots
  obtain ⟨back,stk,live,state⟩ := abi
  have stack : b.regs.rsp = c.frame := by rw [stk,sp]; bv_omega
  have next : At c s b (c.base+119) :=
    ⟨⟨live,stable,state.trans held.saved⟩,back.trans lr,stack⟩
  refine ⟨a,b,pre,run,next,post,?_,?_,cp,tp,time,cfg,sp⟩
  · rw [removed,if_pos yes]
    have identity : Writes c.a id writeView := ⟨fun _ _ _ _ _ _ => rfl⟩
    exact view.trans (identity.apply (s:=peek a.mem) occ .x86_64 data)
  · unfold MeshRemove.X86_64.FlagsResult at flags
    rw [flags,fp]

end Libp2p.GossipPeerDown.X86_64
