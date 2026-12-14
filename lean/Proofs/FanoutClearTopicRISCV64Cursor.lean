import Proofs.FanoutClearTopicRISCV64Snapshot
import Proofs.FanoutClearTopicRISCV64Return
import Proofs.QEventRISCV64Support
import Proofs.QEventRISCV64Interleavings

noncomputable section
namespace Libp2p.FanoutClearTopic.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation applyPeerWrites_regs put_peers)
open VarintLength.RISCV64 (applyPeerWrites patchWord mappedBytes_peers patchWord_commute_peers
  region_contains_offset view_patch_peer patchByte)

set_option maxRecDepth 30000
set_option maxHeartbeats 2500000

variable {c : Call} {p : Mapping} {s t u v : Machine} {n : Nat} {save : Fin 5 → Address}


structure Live (c : Call) (t : Machine) (n : Nat) : Prop where
  stack : t.regs.get? .x2 = some c.frameBase
  state : t.regs.get? .x9 = some c.request.state
  topicPtr : t.regs.get? .x18 = some (address c.request.state c.request.topicOffset)
  index : t.regs.get? .x19 = some (BitVec.ofNat 64 n)
  topic : t.regs.get? .x20 = some (BitVec.ofNat 64 c.request.topic)

theorem Live.transfer (h : Live c t n)
    (same : ∀ r ∈ [Register.x2,.x9,.x18,.x19,.x20], u.regs.get? r = t.regs.get? r) :
    Live c u n :=
  ⟨(same _ (by decide)).trans h.stack,(same _ (by decide)).trans h.state,
    (same _ (by decide)).trans h.topicPtr,(same _ (by decide)).trans h.index,
    (same _ (by decide)).trans h.topic⟩

structure Cursor (c : Call) (p : Mapping) (s t : Machine) (save : Fin 5 → Address) (n : Nat)
    (pc : Address) : Prop where
  stable : Stable p s t
  loaded : Loaded c p t
  atPC : t.regs.get? .PC = some pc
  live : Live c t n
  snap : Snapshot c p s t save n

theorem Cursor.test (e : Entry c p s) (h : Cursor c p s t save n (sitePC c.base 11))
    (valid : n ≤ c.request.peers) :
    ∃ u, ClosedRun c p ([11,12].map (wrapperEvent c n)) t u ∧ Cursor c p s u save n (branchTarget c n) := by
  have header : Header c p s t n := ⟨h.stable,h.loaded,h.atPC,h.live.state,h.live.index,
    (h.snap.leafInput e valid).count⟩
  obtain ⟨a,path,st,code,pc,mem,regs⟩ := comparePeerCount e header valid
  refine ⟨a,path,st,code,pc,h.live.transfer ?_,h.snap.transfer mem⟩
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact regs _ (by decide) (by decide) (by decide)

theorem Cursor.lookup (e : Entry c p s) (h : Cursor c p s t save n (sitePC c.base 13))
    (valid : n < c.request.peers) :
    ∃ u, ClosedRun c p ([13,14,15,16,17,18].map (wrapperEvent c n) ++ nestedTrace c ++
      [19,20,21,22,23].map (wrapperEvent c n)) t u ∧ Cursor c p s u save n (markedTarget c n) ∧
      (∃ v, Inspected c p s v u n) := by
  obtain ⟨a,setup⟩ := setupCall e n h.stable h.loaded h.atPC h.live.stack h.live.state h.live.index h.live.topic
  have alive : Live c a n := by
    apply h.live.transfer
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      exact setup.registers _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have sa : Snapshot c p s a save n :=
    ((h.snap.scratch e 5 (by decide) (BitVec.ofNat 64 n)).scratch e 6
      (by decide) (BitVec.ofNat 64 c.request.topic)).transfer setup.memory
  obtain ⟨b,leafPath,returned⟩ := invokeChecked e setup (sa.leafInput e (Nat.le_of_lt valid)) alive.stack valid
  have bl : Live c b n := by
    apply alive.transfer
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact returned.registers _ rfl
  have sb : Snapshot c p s b save n :=
    (sa.scratch e 7 (by decide) (BitVec.ofNat 64 (c.request.flagsOffset n))).transfer returned.memory
  obtain ⟨d,look⟩ := inspectRow e returned valid bl.stack bl.state (sb.flags e valid)
  refine ⟨d,(setup.run.append leafPath).append look.run,
    ⟨look.stable,look.loaded,look.pc,bl.transfer ?_,sb.transfer look.memory⟩,b,look⟩
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;>
    exact look.registers _ (by decide) (by decide) (by decide) (by decide) (by decide)

def clearing (c : Call) (n : Nat) :=
  (if member (c.request.flags n) then ([24,25,26,27,28] : List (Fin 39)) else []).map (wrapperEvent c n)

theorem Cursor.update (e : Entry c p s) (h : Cursor c p s t save n (markedTarget c n))
    (valid : n < c.request.peers) (look : Inspected c p s v t n) :
    ∃ u, ClosedRun c p (clearing c n ++ [29,30].map (wrapperEvent c n)) t u ∧
      Cursor c p s u save (n+1) (sitePC c.base 11) := by
  have ready : ∃ a, ClosedRun c p (clearing c n) t a ∧ Stable p s a ∧ Loaded c p a ∧
      a.regs.get? .PC = some (sitePC c.base 29) ∧ Live c a n ∧ Snapshot c p s a save (n+1) := by
    cases marked : member (c.request.flags n) with
    | false =>
      have pc := h.atPC
      simp only [markedTarget,marked,Bool.false_eq_true,if_false] at pc
      refine ⟨t,by simp only [clearing,marked,Bool.false_eq_true,if_false,List.map_nil]; exact .done _,
        h.stable,h.loaded,pc,h.live,?_,h.snap.slots⟩
      rw [referenceStep,if_neg (by simp [marked])]
      exact h.snap.outside
    | true =>
      obtain ⟨a,done⟩ := clearMarked e look valid marked h.live.topicPtr (h.snap.count e (Nat.le_of_lt valid))
      refine ⟨a,by simp only [clearing,marked,if_true]; exact done.run,
        done.stable,done.loaded,done.pc,h.live.transfer ?_,(h.snap.clearRow e valid marked).transfer done.memory⟩
      intro r hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact done.registers _ (by decide) (by decide) (by decide)
  obtain ⟨a,code,st,loaded,pc,alive,ss⟩ := ready
  obtain ⟨b,advance⟩ := advanceIndex e st loaded pc alive.index
  have other := advance.registers
  exact ⟨b,code.append advance.run,advance.stable,advance.loaded,advance.pc,
    ⟨(other _ (by decide) (by decide) (by decide)).trans alive.stack,
     (other _ (by decide) (by decide) (by decide)).trans alive.state,
     (other _ (by decide) (by decide) (by decide)).trans alive.topicPtr,advance.index,
     (other _ (by decide) (by decide) (by decide)).trans alive.topic⟩,ss.transfer advance.memory⟩

theorem Cursor.advance (e : Entry c p s) (h : Cursor c p s t save n (sitePC c.base 11))
    (valid : n < c.request.peers) :
    ∃ u, ClosedRun c p (iteration c n) t u ∧ Cursor c p s u save (n+1) (sitePC c.base 11) := by
  obtain ⟨a,first,ha⟩ := Cursor.test e h (Nat.le_of_lt valid)
  simp only [branchTarget,if_pos valid] at ha
  obtain ⟨b,second,hb,_,inspected⟩ := Cursor.lookup e ha valid
  obtain ⟨d,last,hd⟩ := Cursor.update e hb valid inspected
  refine ⟨d,?_,hd⟩
  let wrap := wrapperEvent c n
  have parts : iteration c n = (([11,12].map wrap ++
      ([13,14,15,16,17,18].map wrap ++ nestedTrace c ++ [19,20,21,22,23].map wrap)) ++
      (clearing c n ++ [29,30].map wrap)) := by
    have split : ([11,12,13,14,15,16,17,18] : List (Fin 39)).map wrap =
        [11,12].map wrap ++ [13,14,15,16,17,18].map wrap := rfl
    have middle : (PeerTopicAt.RISCV64.trace c.peerTopic).map (leafEvent c) = nestedTrace c := rfl
    unfold iteration
    rw [middle,show ([11,12,13,14,15,16,17,18] : List (Fin 39)).map (wrapperEvent c n) =
      [11,12].map wrap ++ [13,14,15,16,17,18].map wrap from split]
    simp only [clearing,List.append_assoc,wrap]
  rw [parts]
  exact (first.append second).append last

theorem scan (e : Entry c p s) (saved : Saved c s) (bound : n ≤ c.request.peers) :
    ∃ t, ClosedRun c p (([0,1,2,3,4,5,6,7,8,9,10] : List (Fin 39)).map (wrapperEvent c 0) ++
      (List.range n).flatMap (iteration c)) s t ∧ Cursor c p s t saved.word n (sitePC c.base 11) := by
  induction n with
  | zero =>
    obtain ⟨a,h⟩ := enterScan e saved
    rw [List.range_zero,List.flatMap_nil,List.append_nil]
    exact ⟨a,h.run,h.stable,h.loaded,h.pc,
      ⟨h.stack,h.stateReg,h.addressReg,h.indexReg,h.topicReg⟩,initialSnapshot e h⟩
  | succ n ih =>
    obtain ⟨t,start,ht⟩ := ih (by omega)
    obtain ⟨u,step,hu⟩ := Cursor.advance e ht bound
    rw [List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      ← List.append_assoc]
    exact ⟨u,start.append step,hu⟩

end Libp2p.FanoutClearTopic.RISCV64
