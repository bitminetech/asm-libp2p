import Proofs.PromiseDropPeerRISCV64Memory

noncomputable section
namespace Libp2p.PromiseDropPeer.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation)
open VarintLength.RISCV64 (patchWord applyPeerWrites address_offset region_contains_offset)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {c : Call} {p : Mapping} {s t u v : Machine}

def EventSafe (c : Call) (p : Mapping) (o : Observation) : Prop :=
  match o.data with
  | none => True
  | some (w,a,n) => Access c p w a n

theorem safeWord (e : Entry c p s) (w : Bool) (a : Address)
    (h : if w then c.writable a else c.readable a) : Access c p w a 8 := by
  have read : c.readable a := by
    cases w
    · exact h
    · exact .inl h
  refine ⟨rfl,h,?_,e.ordinaryReads _ read⟩
  exact e.dataSpan read


theorem scanSafe (e : Entry c p s) {cursor : Address} {n : Nat} (rows : Rows c cursor n) :
    ∀ o ∈ scanTrace c cursor n, EventSafe c p o := by
  induction n generalizing cursor with
  | zero =>
    intro o h
    rw [scanTrace,List.mem_singleton] at h
    subst o
    exact True.intro
  | succ n ih =>
    intro o h
    rw [scanTrace,List.mem_append] at h
    rcases h with row | rest
    · simp only [rowTrace,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at row
      rcases row with ((rfl | rfl) | hit) | (rfl | rfl | rfl)
      · exact safeWord e false _ (.inl rows.head)
      · exact True.intro
      · split at hit
        · rw [List.mem_singleton] at hit
          subst o
          exact safeWord e true _ rows.head
        · contradiction
      all_goals exact True.intro
    · exact ih rows.tail o rest

theorem accesses (e : Entry c p s) :
    ∀ o ∈ fullTrace c, ∀ w a n, o.data = some (w,a,n) → Access c p w a n := by
  intro o h w a n data
  have valid : EventSafe c p o := by
    rw [fullTrace,List.mem_append] at h
    rcases h with start | scan
    · simp only [prefixTrace,List.mem_cons,List.not_mem_nil,or_false] at start
      rcases start with rfl | rfl | rfl | rfl | rfl
      · exact safeWord e false _ (.inr (.inl rfl))
      · exact safeWord e false _ (.inr (.inr rfl))
      all_goals exact True.intro
    · exact scanSafe e (allRows c) o scan
  rw [EventSafe,data] at valid
  exact valid

theorem scan_agrees {d : Call} (base : c.base = d.base) (cursor : Address) (n : Nat)
    (same : ∀ i < n, c.original (record cursor i) = c.key ↔ d.original (record cursor i) = d.key) :
    scanTrace c cursor n = scanTrace d cursor n := by
  induction n generalizing cursor with
  | zero => simp only [scanTrace,event,base]
  | succ n ih =>
    have h := same 0 (Nat.zero_lt_succ _)
    rw [record_zero] at h
    have eq : (c.original cursor == c.key) = (d.original cursor == d.key) :=
      Bool.eq_iff_iff.mpr (by simpa only [beq_iff_eq] using h)
    rw [scanTrace,scanTrace,eq,ih _ (fun i hi => by rw [shift_row]; exact same _ (Nat.succ_lt_succ hi))]
    simp only [rowTrace,event,base]

theorem traceAgreement {d : Call} (h : PublicAgreement c d) : fullTrace c = fullTrace d := by
  obtain ⟨base,_,state,query,offset,_,hits⟩ := h
  have table : c.table = d.table := by simp only [Call.table,state,offset]
  rw [table] at hits
  unfold fullTrace
  rw [table, scan_agrees base _ _ hits]
  simp only [prefixTrace,event,base,query,Call.header,state]

theorem scan_bound (c : Call) (cursor : Address) (n : Nat) :
    (scanTrace c cursor n).length ≤ 7 * n + 1 := by
  induction n generalizing cursor with
  | zero => simp [scanTrace]
  | succ n ih =>
    have tail := ih (cursor + 56)
    rw [scanTrace,List.length_append]
    have row : (rowTrace c cursor (c.original cursor == c.key)).length ≤ 6 := by
      unfold rowTrace
      split <;> simp
    omega

theorem bound (c : Call) : (fullTrace c).length ≤ 7 * capacity + 6 := by
  rw [fullTrace,List.length_append]
  have start : (prefixTrace c).length = 5 := rfl
  have tail := scan_bound c c.table capacity
  omega

end Libp2p.PromiseDropPeer.RISCV64
