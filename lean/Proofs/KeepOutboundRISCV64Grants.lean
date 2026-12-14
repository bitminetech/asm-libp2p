import Proofs.KeepOutboundRISCV64Swap
import Proofs.KeepOutboundRISCV64Reverse
import Proofs.KeepOutboundRISCV64Start

namespace Libp2p.KeepOutbound.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline
open Discv5.RISCV64.LinuxRAM hiding Placement
open Reference.KeepOutbound
open VarintLength.RISCV64 (patchWord applyPeerWrites applyPeerWrites_regs put_patch_commute
  mappedBytes_peers patchWord_commute_peers address_offset patchWord_mem_congr)
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000

variable {c : Call} {p : Mapping} {s t u : Machine}
  {saved : Fin 13 → Address} {i j : Fin 83}


variable {x y n : Nat} {ps : List Peer} {bit : Bool}

def Safe (c : Call) (tr : List Observation) := ∀ e ∈ tr, Permitted c e

theorem Safe.join {xs ys : List Observation} (a : Safe c xs) (b : Safe c ys) : Safe c (xs++ys) := by
  intro ev he
  exact (List.mem_append.mp he).elim (a ev) (b ev)

theorem permitStatic (e : Entry c p s saved) (i : Fin 83) : Permitted c (eventAt c i) := by
  intro w a n h
  have span (k : Nat) (hk : k ≤ 16) : Span (limitsRegion c) (c.limits + N k) 8 :=
    bytes_span (e.valid _ (by simp [regions])) k 8 (by change k+8 ≤ 24;omega)
  have first : Span (limitsRegion c) c.limits 8 := by simpa [N] using span 0 (by decide)
  simp only [eventAt] at h
  split at h
  · cases h;exact .inl ⟨_,rfl,rfl⟩
  split at h
  · cases h;exact .inl ⟨_,rfl,rfl⟩
  split at h <;> cases h
  all_goals first
    | exact .inl ⟨14,rfl,rfl⟩
    | exact .inl ⟨15,rfl,rfl⟩
    | exact .inr (.inr ⟨rfl,rfl,.inr first⟩)
    | exact .inr (.inr ⟨rfl,rfl,.inr (span 8 (by decide))⟩)
    | exact .inr (.inr ⟨rfl,rfl,.inr (span 16 (by decide))⟩)

theorem staticSafe (e : Entry c p s saved) (sites : List (Fin 83)) : Safe c (sites.map (eventAt c)) := by
  intro ev he
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
  exact permitStatic e i

theorem leafSafe (e : Entry c p s saved) (perm : ps.Perm c.input.peers)
    (known : Classified c.input.outbound ps x bit) : Safe c (leafTrace c ps x) := by
  obtain ⟨v,seen,_⟩ := known
  have hv := perm.subset (List.mem_of_getElem? seen)
  have hx := (List.getElem?_eq_some_iff.mp seen).choose
  rw [perm.length_eq] at hx
  intro ev he w a n h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
  simp only [publicEvent,childEvent,seen,Option.getD_some] at h
  split at h <;> cases h
  · exact .inl ⟨14,rfl,rfl⟩
  · exact .inr (.inl ⟨x,hx,rfl,rfl⟩)
  · rename_i hi
    have ind : i = 4 := Fin.ext hi
    subst i
    refine .inr (.inr ⟨?_,rfl,.inl (tableSpan e)⟩)
    change decide (outboundBase c.base + 10#64 = outboundBase c.base + 30#64) = false
    simp
  · rename_i hi
    have ind : i = 9 := Fin.ext hi
    subst i
    refine .inr (.inr ⟨?_,rfl,.inl (flagsSpan e hv)⟩)
    change decide (outboundBase c.base + 26#64 = outboundBase c.base + 30#64) = false
    simp
  · exact .inl ⟨15,rfl,rfl⟩

theorem invokeSafe (e : Entry c p s saved) (d : Fin 3) (perm : ps.Perm c.input.peers)
    (known : Classified c.input.outbound ps x bit) : Safe c (invokeTrace c d ps x) :=
  ((staticSafe e [prep d 0,prep d 1,prep d 2,prep d 3,prep d 4,callSite d]).join
    (leafSafe e perm known)).join (staticSafe e [resumeSite d])

theorem swapSafe (e : Entry c p s saved) (hx : x < c.input.peers.length) (hy : y < c.input.peers.length) :
    Safe c (swapTrace c x y) := by
  apply (staticSafe e [56,57,58,59]).join
  change Safe c ([atCell c 60 false x,atCell c 61 false y,atCell c 62 true y,atCell c 63 true x] ++
    [eventAt c 64,eventAt c 65,eventAt c 66])
  refine Safe.join ?_ (staticSafe e [64,65,66])
  intro ev he w a n h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl <;> cases h
  all_goals first | exact .inr (.inl ⟨x,hx,rfl,rfl⟩) | exact .inr (.inl ⟨y,hy,rfl,rfl⟩)

end Libp2p.KeepOutbound.RISCV64
