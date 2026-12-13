import Proofs.SendsPartialRISCV64Execution

namespace Libp2p.SendsPartial.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation)
open VarintLength.RISCV64 (patchWord address_offset region_contains_offset)
open ShellPollSet.RISCV64 (patchWord_outside)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000

private theorem disjoint_offsets (base : Address) (left right delta : Nat)
    (spread : right ≤ delta) (fits : delta + left ≤ 2^64)
    (i j : Nat) (hi : i < left) (hj : j < right) :
    base + BitVec.ofNat 64 i ≠ (base - BitVec.ofNat 64 delta) + BitVec.ofNat 64 j := by
  intro same
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc] at same
  have cancel := (BitVec.add_right_inj base).mp same
  have moved := congrArg (fun a => BitVec.ofNat 64 delta + a) cancel
  dsimp only at moved
  rw [← BitVec.add_assoc, show BitVec.ofNat 64 delta + -BitVec.ofNat 64 delta = 0#64 by rw [← BitVec.sub_eq_add_neg, BitVec.sub_self], BitVec.zero_add] at moved
  have n := congrArg BitVec.toNat moved
  have di : delta + i < 2^64 := by omega
  have dj : j < 2^64 := by omega
  rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt di, Nat.mod_eq_of_lt dj] at n
  omega

private theorem wrapper_flags (c : Call) (i j : Nat) (hi : i < executableExtent)
    (hj : j < PartialFlags.RISCV64.executableExtent) :
    c.base + BitVec.ofNat 64 i ≠ flagsEntry c.base + BitVec.ofNat 64 j :=
  disjoint_offsets c.base _ _ 176 (by decide) (by decide) i j hi hj

private theorem wrapper_topic (c : Call) (i j : Nat) (hi : i < executableExtent)
    (hj : j < TopicAt.RISCV64.executableExtent) :
    c.base + BitVec.ofNat 64 i ≠ topicEntry c.base + BitVec.ofNat 64 j :=
  disjoint_offsets c.base _ _ 16432 (by decide) (by decide) i j hi hj

private theorem flags_topic (c : Call) (i j : Nat) (hi : i < PartialFlags.RISCV64.executableExtent)
    (hj : j < TopicAt.RISCV64.executableExtent) :
    flagsEntry c.base + BitVec.ofNat 64 i ≠ topicEntry c.base + BitVec.ofNat 64 j := by
  have shifted : flagsEntry c.base - BitVec.ofNat 64 16208 = topicEntry c.base := by
    unfold flagsEntry topicEntry
    rw [BitVec.sub_sub]; rfl
  rw [← shifted]
  exact disjoint_offsets _ _ _ 16208 (by decide) (by decide) i j hi hj

private theorem wrapper_bound (i : Fin 27) : (siteAt i).offset < executableExtent := by
  have b := site_bounds (show siteAt i ∈ sites from List.getElem_mem i.isLt)
  omega

private theorem flags_bound {i : PartialFlags.RISCV64.Site} (h : i ∈ PartialFlags.RISCV64.sites) :
    i.offset < PartialFlags.RISCV64.executableExtent := by
  have b := PartialFlags.RISCV64.site_bounds h
  omega

private theorem topic_bound {i : TopicAt.RISCV64.Site} (h : i ∈ TopicAt.RISCV64.sites) :
    i.offset < TopicAt.RISCV64.executableExtent := by
  have b := TopicAt.RISCV64.site_bounds h
  omega

theorem Step.code {c : Call} {p : Placement} {root s t : Machine} (entry : Entry c p root)
    {event : Observation} (r : Step c s t event) :
    c.text.Contains event.pc ∨ c.flagsText.Contains event.pc ∨ c.topicText.Contains event.pc := by
  cases r with
  | wrapper i _ =>
    exact .inl (region_contains_offset _ (entry.valid c.text (by simp [Call.regions])) _ (wrapper_bound i))
  | flags site member _ _ _ _ =>
    exact .inr (.inl (region_contains_offset _ (entry.valid c.flagsText (by simp [Call.regions])) _
      (flags_bound member)))
  | topic leaf =>
    obtain ⟨site, member, _, _, _, _, _, event⟩ := leaf.site
    rw [event]
    exact .inr (.inr (region_contains_offset _ (entry.valid c.topicText (by simp [Call.regions])) _
      (topic_bound member)))

private theorem handle_encoding_eq {a b : Handle.RISCV64.Encoding}
    (h : Handle.RISCV64.Encoding.fetchResult a = Handle.RISCV64.Encoding.fetchResult b) :
    a = b := by cases a <;> cases b <;> simp_all [Handle.RISCV64.Encoding.fetchResult]

private theorem topic_encoding_eq {a b : TopicAt.RISCV64.Encoding}
    (h : TopicAt.RISCV64.Encoding.fetchResult a = TopicAt.RISCV64.Encoding.fetchResult b) :
    a = b := by cases a <;> cases b <;> simp_all [TopicAt.RISCV64.Encoding.fetchResult]

private theorem same_step {c : Call} {s t u : Machine} {event other : Observation}
    (first : Step c s t event) (next : Step c s u other) : t = u := by
  cases first with
  | wrapper i ran =>
    obtain ⟨pc, fetched, decoded, retired⟩ := ran
    cases next with
    | wrapper j ran' =>
      obtain ⟨_, fetched', decoded', retired'⟩ := ran'
      have enc := handle_encoding_eq (EStateM.Result.ok.inj (fetched.symm.trans fetched')).1
      rw [enc] at decoded retired
      have inst := (EStateM.Result.ok.inj (decoded.symm.trans decoded')).1
      rw [inst] at retired
      exact (EStateM.Result.ok.inj (retired.symm.trans retired')).2
    | flags j member pc' _ _ _ =>
      exact False.elim (wrapper_flags c _ _ (wrapper_bound i) (flags_bound member)
        (Option.some.inj (pc.symm.trans pc')))
    | topic ran' =>
      obtain ⟨j, member, _, pc', _, _, _, _⟩ := ran'.site
      exact False.elim (wrapper_topic c _ _ (wrapper_bound i) (topic_bound member)
        (Option.some.inj (pc.symm.trans pc')))
  | flags i member pc fetched decoded retired =>
    cases next with
    | wrapper j ran =>
      exact False.elim (wrapper_flags c _ _ (wrapper_bound j) (flags_bound member)
        (Option.some.inj (ran.1.symm.trans pc)))
    | flags j _ _ fetched' decoded' retired' =>
      have enc := handle_encoding_eq (EStateM.Result.ok.inj (fetched.symm.trans fetched')).1
      rw [enc] at decoded retired
      have inst := (EStateM.Result.ok.inj (decoded.symm.trans decoded')).1
      rw [inst] at retired
      exact (EStateM.Result.ok.inj (retired.symm.trans retired')).2
    | topic ran' =>
      obtain ⟨j, seen, _, pc', _, _, _, _⟩ := ran'.site
      exact False.elim (flags_topic c _ _ (flags_bound member) (topic_bound seen)
        (Option.some.inj (pc.symm.trans pc')))
  | topic ran =>
    obtain ⟨i, member, _, pc, fetched, decoded, retired, _⟩ := ran.site
    cases next with
    | wrapper j ran' =>
      exact False.elim (wrapper_topic c _ _ (wrapper_bound j) (topic_bound member)
        (Option.some.inj (ran'.1.symm.trans pc)))
    | flags j seen pc' _ _ _ =>
      exact False.elim (flags_topic c _ _ (flags_bound seen) (topic_bound member)
        (Option.some.inj (pc'.symm.trans pc)))
    | topic ran' =>
      obtain ⟨j, _, _, _, fetched', decoded', retired', _⟩ := ran'.site
      have enc := topic_encoding_eq (EStateM.Result.ok.inj (fetched.symm.trans fetched')).1
      rw [enc] at decoded retired
      have inst := (EStateM.Result.ok.inj (decoded.symm.trans decoded')).1
      rw [inst] at retired
      exact (EStateM.Result.ok.inj (retired.symm.trans retired')).2

theorem Retires.unique {c : Call} {s t u : Machine} {events : List Observation}
    (r : Retires c events s t) (q : Retires c events s u) : t = u := by
  induction r generalizing u with
  | done => cases q; rfl
  | next first _ ih =>
    cases q with
    | next other later =>
      have same := same_step first other
      cases same
      exact ih later

theorem Retires.code {c : Call} {p : Placement} {root s t : Machine} (entry : Entry c p root)
    {events : List Observation} (r : Retires c events s t) {event : Observation} (member : event ∈ events) :
    c.text.Contains event.pc ∨ c.flagsText.Contains event.pc ∨ c.topicText.Contains event.pc := by
  induction r with
  | done => exact (List.not_mem_nil member).elim
  | next head _ ih =>
    rcases List.mem_cons.mp member with rfl | h
    · exact head.code entry
    · exact ih h

theorem final_outside (c : Call) (p : Placement) (s : Machine) (a : Address)
    (away : ¬ WriteAllowed c p a) :
    (finalState c p s).mem[a.toNat]? = s.mem[a.toNat]? := by
  have awayWord (address : Address) (owned : c.writable address) :
      ∀ i < 8, a ≠ p.physical address + BitVec.ofNat 64 i :=
    fun i hi eq => away ⟨address, owned, i, hi, eq⟩
  unfold finalState
  dsimp only
  rw [patchWord_outside _ _ _ _ (awayWord c.output (.inl rfl)),
    patchWord_outside _ _ _ _ (awayWord (c.slot 5) (slot_permitted c 5)),
    patchWord_outside _ _ _ _ (awayWord (c.slot 4) (slot_permitted c 4)),
    patchWord_outside _ _ _ _ (awayWord (c.slot 3) (slot_permitted c 3)),
    patchWord_outside _ _ _ _ (awayWord (c.slot 2) (slot_permitted c 2)),
    patchWord_outside _ _ _ _ (awayWord (c.slot 1) (slot_permitted c 1)),
    patchWord_outside _ _ _ _ (awayWord (c.slot 0) (slot_permitted c 0))]

theorem trace_bound (c : Call) : (trace c).length ≤ 64 := by
  simp only [trace, PartialFlags.RISCV64.publicTrace, TopicAt.RISCV64.trace,
    TopicAt.RISCV64.path, List.length_append, List.length_map]
  unfold PartialFlags.RISCV64.path
  split <;> (try split) <;> decide +kernel

end Libp2p.SendsPartial.RISCV64
