import Proofs.KeepOutboundPlan
import Proofs.KeepOutboundReference

namespace Libp2p.KeepOutbound

open Reference.KeepOutbound
set_option maxHeartbeats 1200000

/-- A cursor retains the original classification at every position the loop
    can still inspect, even when other positions have already been exchanged. -/
def Unvisited (f : Peer → Bool) (peers : List Peer) (pending : List MarkedPosition) : Prop :=
  ∀ point ∈ pending, ∃ v, peers[point.1]? = some v ∧ f v = point.2

def Forward (i : Nat) (todo : List MarkedPosition) : Prop :=
  todo.map Prod.fst = List.range' i todo.length

def Backward (j : Nat) (todo : List MarkedPosition) : Prop :=
  todo.map Prod.fst = (List.range j).reverse

theorem forward_head {i k : Nat} {b : Bool} {xs : List MarkedPosition}
    (h : Forward i ((k,b)::xs)) : k = i ∧ Forward (i+1) xs := by
  simpa [Forward,List.range'_succ] using h

theorem backward_head {j k : Nat} {b : Bool} {xs : List MarkedPosition}
    (h : Backward j ((k,b)::xs)) : j = k+1 ∧ Backward k xs := by
  cases j with
  | zero => simp [Backward] at h
  | succ j =>
    simp only [Backward,List.range_succ,List.reverse_append,List.reverse_singleton,
      List.singleton_append,List.map_cons,List.cons.injEq] at h
    exact ⟨by rw [h.1],by rw [h.1];exact h.2⟩

theorem backward_nil {j : Nat} (h : Backward j []) : j = 0 := by
  have := congrArg List.length h
  simpa using this.symm

theorem backward_length {j : Nat} {xs : List MarkedPosition} (h : Backward j xs) :
    xs.length = j := by simpa using congrArg List.length h

theorem stillUnvisited {f : Peer → Bool} {peers : List Peer} {i j : Nat}
    {xs ys : List MarkedPosition} (left : Backward j xs) (right : Forward (i+1) ys)
    (apart : j < i) (u : Unvisited f peers xs) (v : Unvisited f peers ys) :
    Unvisited f (exchange peers (j,i)) xs ∧ Unvisited f (exchange peers (j,i)) ys := by
  constructor
  · intro pt mem
    have lt : pt.1 < j := by
      have h := List.mem_map_of_mem (f:=Prod.fst) mem
      rw [left,List.mem_reverse,List.mem_range] at h
      exact h
    rw [exchange_other _ _ _ (by exact Nat.ne_of_gt lt) (by change i ≠ _;omega)]
    exact u pt mem
  · intro pt mem
    have gt : i+1 ≤ pt.1 := by
      have h := List.mem_map_of_mem (f:=Prod.fst) mem
      rw [right,List.mem_range'] at h
      obtain ⟨n,_,eq⟩ := h
      omega
    rw [exchange_other _ _ _ (by change j ≠ _;omega) (by change i ≠ _;omega)]
    exact v pt mem

theorem markForward (f : Peer → Bool) (peers : List Peer) (start : Nat) :
    Forward start (mark f peers start) := by
  simp [Forward,mark,List.map_map,Function.comp_def,List.zipIdx_map_snd]

theorem initialCursors (input : Input) :
    let j := prefixSize input
    let xs := (mark input.outbound (input.peers.take j) 0).reverse
    let ys := mark input.outbound (input.peers.drop j) j
    Backward j xs ∧ Forward j ys ∧ Unvisited input.outbound input.peers xs ∧
      Unvisited input.outbound input.peers ys ∧ j + ys.length = input.peers.length := by
  dsimp only
  have le : prefixSize input ≤ input.peers.length := Nat.min_le_right _ _
  refine ⟨?_,markForward _ _ _,?_,?_,?_⟩
  · rw [Backward,List.map_reverse, (show _ = _ from markForward _ _ _)]
    simp [mark,Nat.min_eq_left le,List.range_eq_range']
  · intro pt mem
    rw [List.mem_reverse,mark,List.mem_map] at mem
    obtain ⟨⟨v,i⟩,h,rfl⟩ := mem
    have lt := List.snd_lt_of_mem_zipIdx h
    simp only [List.length_take,Nat.min_eq_left le,Nat.add_zero] at lt
    have cell := List.mem_zipIdx_iff_getElem?.mp h
    rw [List.getElem?_take,if_pos lt] at cell
    exact ⟨v,cell,rfl⟩
  · intro pt mem
    rw [mark,List.mem_map] at mem
    obtain ⟨⟨v,i⟩,h,rfl⟩ := mem
    obtain ⟨lo,cell⟩ := List.mem_zipIdx_iff_le_and_getElem?_sub.mp h
    rw [List.getElem?_drop, show prefixSize input + (i - prefixSize input) = i by omega] at cell
    exact ⟨v,cell,rfl⟩
  · simp only [mark,List.length_map,List.length_zipIdx,List.length_drop]
    omega

end Libp2p.KeepOutbound
