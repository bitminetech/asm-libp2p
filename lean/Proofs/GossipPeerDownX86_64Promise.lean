import Proofs.PromiseDropPeerX86_64Equal
import Proofs.GossipPeerDownX86_64Slots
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
set_option maxHeartbeats 850000

open PromiseDropPeer (capacity record afterDeparture)
open PromiseDropPeer.X86_64 (sweep)

theorem outsideSlots (e : Boundary rights c s) (h : c.localWord x) : ¬c.a.promise x := by
  intro promise
  have data : c.a.dataWord x := .inr (.inr (.inl promise))
  have hx : covers x 8 (x+word 0) := ⟨0,by decide,rfl⟩
  exact (e.stackApart _ (e.slot x h _ hx)).1 (e.geometry.withinState x data _ hx)

theorem outsideInput (e : Boundary rights c s) (h : c.a.input x) : ¬c.a.promise x := by
  intro promise
  have data : c.a.dataWord x := .inr (.inr (.inl promise))
  have hx : covers x 8 (x+word 0) := ⟨0,by decide,rfl⟩
  exact e.geometry.privateState _ (e.geometry.withinState x data _ hx) (e.geometry.withinInput x h _ hx)

theorem sweptSlots (e : Boundary rights c s) (h : Entered c s t) {key : Word}
    (mem : u.mem = sweep t.mem key c.a.table capacity t.mem) :
    Slots c s u.mem c.a.cell c.a.topic (word c.a.q.rows.length) := by
  have old := initial e h
  have keep (a : Word) (ok : c.localWord a) : peek u.mem a = peek t.mem a := by
    rw [mem]
    exact sweepKeep (m:=t.mem) e _ _ (.inl ok) (outsideSlots e ok)
  have retSafe : ¬c.a.promise c.stack := by
    intro hit
    exact e.returnApart (c.stack+word 0) (.inr ⟨c.stack,.inl hit,0,by decide,rfl⟩) ⟨0,by decide,rfl⟩
  have link : peek u.mem c.stack = c.caller := by
    rw [mem,sweepKeep (m:=t.mem) (x:=c.stack) e _ _ (.inr (.inr (.inr rfl))) retSafe]
    exact old.link
  exact ⟨link,(keep (c.frame+8) (.inl rfl)).trans old.time,
    (keep (c.frame+16) (.inr (.inl rfl))).trans old.cfg,
    (keep (c.frame+24) (.inr (.inr (.inl rfl)))).trans old.left,
    (keep (c.frame+32) (.inr (.inr (.inr (.inl rfl))))).trans old.cellAt,
    (keep (c.frame+40) (.inr (.inr (.inr (.inr (.inl rfl)))))).trans old.topicAt⟩

theorem dropped (e : Boundary rights c s) (h : Entered c s t)
    (mem : u.mem = sweep t.mem c.a.q.peer c.a.table capacity t.mem)
    (hit : ∀ j < capacity, peek u.mem (record c.a.table j) =
      afterDeparture c.a.q.peer (peek t.mem (record c.a.table j))) :
    agrees c.a (peek u.mem) (drop c.a (peek s.mem)) := by
  classical
  have sameData : agrees c.a (peek t.mem) (peek s.mem) := by
    rw [h.memory]
    exact keepData e (local5 e)
  intro a ha
  rw [drop_spec]
  split
  · rename_i yes
    obtain ⟨j,hj,rfl⟩ := yes
    rw [hit j hj,sameData _ ha]
  · rename_i no
    rw [mem,sweepKeep (m:=t.mem) (x:=a) e _ _ (.inr (.inl ha)) no]
    exact sameData _ ha

theorem entryFacts (e : Boundary rights c s) (h : Entered c s t) :
    PromiseDropPeer.X86_64.peer t = c.a.q.peer ∧ PromiseDropPeer.X86_64.table t c.a.q.promiseOffset = c.a.table := by
  have left : peek t.mem c.a.request = c.a.q.peer := by
    rw [h.memory]
    exact (keepInput (x:=c.a.request) e (local5 e) (.inl rfl)).trans e.inputs.id
  change peek t.mem (arg t) = c.a.q.peer ∧ ptr t + word c.a.q.promiseOffset = c.a.table
  rw [h.request,h.state]
  exact ⟨left,rfl⟩

theorem resume (e : Boundary rights c s) (h : Entered c s t) :
    ∃ u, PromiseDropPeer.X86_64.Run (dropRights rights) (c.base-4112) t c.a.q.promiseOffset u ∧
      At c s u (c.base+63) ∧ u.mxcsr = s.mxcsr ∧
      Slots c s u.mem c.a.cell c.a.topic (word c.a.q.rows.length) ∧
      agrees c.a (peek u.mem) (drop c.a (peek s.mem)) ∧
      Pending c.a (peek u.mem) c.a.cell c.a.topic c.a.q.rows ∧
      (PromiseDropPeer.X86_64.events (c.base-4112) t c.a.q.promiseOffset).length ≤ 8*capacity+8 := by
  have entry := dropEntry e h
  obtain ⟨key,table⟩ := entryFacts e h
  obtain ⟨u,run,⟨_,live,mem,hits⟩,pc,stk,pres,bound⟩ := PromiseDropPeer.X86_64.complete entry
  have link : PromiseDropPeer.X86_64.caller t = c.base+63 := by
    unfold PromiseDropPeer.X86_64.caller
    rw [h.stack,h.memory]
    exact slotM8 e
  rw [key,table] at mem
  rw [key,table] at hits
  have stable : Stable c.owned s.mem u.mem := by
    rw [mem]
    exact sweepStable e h.held.stable _ _ _ _ (fun j hj => ⟨j,hj,rfl⟩)
  have out := dropped e h mem hits
  have clock : peek u.mem c.a.time = peek s.mem c.a.time := by
    have hx : c.a.input c.a.time := .inr (.inl rfl)
    rw [mem,sweepKeep (m:=t.mem) (x:=c.a.time) e _ _ (.inr (.inr (.inl hx))) (outsideInput e hx),h.memory]
    exact keepInput e (local5 e) hx
  have cfg : peek u.mem c.a.scoring = peek s.mem c.a.scoring := by
    have no : ¬c.a.promise c.a.scoring := by
      rintro ⟨j,hj,eq⟩
      have hd := e.geometry.promiseLayout.tableAfterHeader
      have ht := e.geometry.promiseLayout.tableFits
      have he := e.geometry.promiseLayout.stateSpan
      unfold PromiseDropPeer.stateFixedBytes at hd
      unfold PromiseDropPeer.capacity PromiseDropPeer.recordBytes at ht
      unfold Args.scoring Args.table record PromiseDropPeer.recordBytes word at eq
      unfold capacity at hj
      rw [BitVec.add_assoc,← BitVec.ofNat_add] at eq
      have cancel : ∀ a b d : Word, a+b = a+d → b=d := by intros; bv_omega
      have norm := congrArg BitVec.toNat (cancel _ _ _ eq)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at norm
      change 920 = _ at norm
      omega
    rw [mem,sweepKeep (m:=t.mem) (x:=c.a.scoring) e _ _ (.inr (.inl (.inl rfl))) no,h.memory]
    exact keepData e (local5 e) _ (.inl rfl)
  refine ⟨u,run,?_,?_,sweptSlots e h mem,out,drop_preserves e.geometry e.inputs clock cfg out,bound⟩
  all_goals obtain ⟨a,b,d,f,g,j,_,_,_,_,_,_,fs,gs,vm,fp,mm⟩ := pres
  · refine ⟨⟨live,stable,?_⟩,pc.trans link,?_⟩
    · apply Eq.trans _ h.held.saved
      simp only [ScoreMeshLeave.X86_64.saved,a,b,d,f,g,j,fs,gs,vm,mm]
    · rw [stk,h.stack]; bv_omega
  · exact fp.trans h.flags

end Libp2p.GossipPeerDown.X86_64
