import Proofs.AppStreamARM64Serial
import Requirements.AppStreamARM64Equal

namespace Libp2p.AppStream.ARM64

open Arm64
open MplexHeader (Span Disjoint subspan)
open MplexHeader.ARM64.Memory (Agree)
open VarintLength.ARM64 (read64_after_write64 write8_perm)

variable [placement : Placement] [streamPlacement : Stream.ARM64.Placement]

set_option maxRecDepth 7000
set_option maxHeartbeats 900000

theorem appLocation {base : Val} {s t : State} {event : Access}
    (edge : Step base s t event) :
    Span base 76 event.1 ∨ Span (leaf base) 52 event.1 ∨ Span (slotCode base) 76 event.1 := by
  cases edge with
  | app i _ pc _ _ => exact .inl ⟨4 * i.val, by have := i.isLt; omega, pc⟩
  | stream e =>
    have run := Stream.ARM64.Retires.next e (.done _)
    exact .inr (Stream.ARM64.retire_pc run List.mem_cons_self)

theorem sameStep {base : Val} {s a b : State} {event other : Access}
    (appStream : Disjoint base 76 (leaf base) 52)
    (appSlot : Disjoint base 76 (slotCode base) 76)
    (streamSlot : Disjoint (leaf base) 52 (slotCode base) 76)
    (first : Step base s a event) (second : Step base s b other) (same : event.1 = other.1) :
    a = b := by
  cases first with
  | app i _ pc fetched _ =>
    cases second with
    | app j _ _ found _ =>
      rw [fetched] at found
      rw [Option.some.inj found]
    | stream inner =>
      have code : Span base 76 s.pc := ⟨4 * i.val, by have := i.isLt; omega, pc⟩
      change s.pc = other.1 at same
      rw [same] at code
      have run := Stream.ARM64.Retires.next inner (.done _)
      rcases Stream.ARM64.retire_pc run List.mem_cons_self with leafHit | slotHit
      · exact (appStream _ code leafHit).elim
      · exact (appSlot _ code slotHit).elim
  | stream one =>
    cases second with
    | app i _ pc _ _ =>
      have code : Span base 76 s.pc := ⟨4 * i.val, by have := i.isLt; omega, pc⟩
      change event.1 = s.pc at same
      rw [← same] at code
      have run := Stream.ARM64.Retires.next one (.done _)
      rcases Stream.ARM64.retire_pc run List.mem_cons_self with leafHit | slotHit
      · exact (appStream _ code leafHit).elim
      · exact (appSlot _ code slotHit).elim
    | stream two => exact Stream.ARM64.same_step streamSlot one two same

theorem unique {base : Val} {s a b : State} {extent : Nat} {g : Geometry}
    (entry : Entry base s extent g) {events : List Access}
    (first : Retires base events start a) (second : Retires base events start b) : a = b := by
  induction first generalizing b with
  | done => cases second; rfl
  | next step _ tail =>
    cases second with
    | next other remaining =>
      cases sameStep entry.appStreamApart entry.appSlotApart entry.streamSlotApart step other rfl
      exact tail remaining

theorem neverReturnsEarly {base : Val} {s final : State} {extent : Nat} {g : Geometry}
    (entry : Entry base s extent g) (run : Serial base s g final)
    (event : Access) (member : event ∈ fullTrace base s g) : event.1 ≠ s.readReg64 .lr := by
  have address {a b : State} {path : List Access}
      (run : Retires base path a b) (present : event ∈ path) :
      Span base 76 event.1 ∨ Span (leaf base) 52 event.1 ∨ Span (slotCode base) 76 event.1 := by
    induction run with
    | done => exact (List.not_mem_nil present).elim
    | next edge _ remaining =>
      rcases List.mem_cons.mp present with rfl | rest
      · exact appLocation edge
      · exact remaining rest
  intro equals
  rcases address run.run member with h | h | h
  · exact entry.returnOutside.1 (equals ▸ h)
  · exact entry.returnOutside.2.1 (equals ▸ h)
  · exact entry.returnOutside.2.2 (equals ▸ h)

theorem memoryOutside {base : Val} {s : State} {g : Geometry}
    (p : Val) (privateAway : ¬ Span (wholeFrame s) 96 p) (outAway : ¬ Span (output s) 8 p) :
    (finalMemory base s g).cells p = s.mem.cells p := by
  have atP : Span p 1 p := ⟨0, by decide, (BitVec.add_zero _).symm⟩
  have outside1 {q : Val} (own : Span p 1 q) : q = p := by
    obtain ⟨i, hi, eq⟩ := own
    have zero : i = 0 := by omega
    subst i
    exact eq.trans (BitVec.add_zero _)
  have privateGuard : Disjoint p 1 (wholeFrame s) 96 := fun q own hit =>
    privateAway (outside1 own ▸ hit)
  have frame : Disjoint p 1 (wholeFrame s) 48 := fun q own hit =>
    privateGuard q own (subspan (offset := 0) (size := 48) (by decide) (by simpa using hit))
  have buffer : Disjoint p 1 (callOutput s) 8 := fun q own hit =>
    privateGuard q own (outputInFrame s hit)
  have out : Disjoint p 1 (output s) 8 := fun q own hit => outAway (outside1 own ▸ hit)
  have agree := Agree.write64 ((nestedAgree base s g frame buffer).trans
    (prefixAgree s (appFrameApart privateGuard))) out (value := result s g)
  exact agree p atP

theorem memoryPerm {base : Val} {s final : State} {g : Geometry}
    (run : Serial base s g final) (p : Val) : final.mem.perm p = s.mem.perm p := by
  rw [run.mem, finalMemory]
  have same (m : Memory) (a value : Val) : (m.write64 a value).perm p = m.perm p := by
    simp only [Memory.write64, write8_perm]
  rw [same, Stream.ARM64.final_perm]
  change (prefixMemory s).perm p = _
  unfold prefixMemory
  rw [same, same, same, same]

omit placement streamPlacement in
theorem frameFootprint (s : State) (off : Nat) (slot : Fin 12)
    (h : off = 8 * slot.val) : AuthorizedAccess s extent (wholeFrame s + BitVec.ofNat 64 off) 8 w :=
  .inl ⟨rfl, slot, congrArg (fun n => wholeFrame s + BitVec.ofNat 64 n) h⟩

omit placement streamPlacement in
theorem savedFootprint (s : State) (i : Fin 6) :
    AuthorizedAccess s extent (frame s + BitVec.ofNat 64 (8 * i.val)) 8 w := by
  have delta : frame s = wholeFrame s + 48#64 := by
    simp only [frame, Stream.ARM64.frame, wholeFrame, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  rw [delta, BitVec.add_assoc, ← show BitVec.ofNat 64 (48 + 8 * i.val) =
    48#64 + BitVec.ofNat 64 (8 * i.val) from BitVec.ofNat_add _ _]
  exact frameFootprint s _ ⟨6 + i.val, by have := i.isLt; omega⟩ (by simp [Nat.mul_add])

omit placement streamPlacement in
theorem saved0 (s : State) : AuthorizedAccess s extent (frame s) 8 w := by
  have h := savedFootprint (extent := extent) (w := w) s 0
  change AuthorizedAccess s extent (frame s + 0#64) 8 w at h
  rw [BitVec.add_zero] at h
  exact h

omit placement streamPlacement in
theorem saved1 (s : State) : AuthorizedAccess s extent (frame s + 8) 8 w := by
  have h := savedFootprint (extent := extent) (w := w) s 1
  change AuthorizedAccess s extent (frame s + 8#64) 8 w at h
  exact h

omit placement streamPlacement in
theorem saved2 (s : State) : AuthorizedAccess s extent (frame s + 16) 8 w := by
  have h := savedFootprint (extent := extent) (w := w) s 2
  change AuthorizedAccess s extent (frame s + 16#64) 8 w at h
  exact h

omit placement streamPlacement in
theorem saved3 (s : State) : AuthorizedAccess s extent (frame s + 24) 8 w := by
  have h := savedFootprint (extent := extent) (w := w) s 3
  change AuthorizedAccess s extent (frame s + 24#64) 8 w at h
  exact h

omit placement streamPlacement in
theorem saved4 (s : State) : AuthorizedAccess s extent (frame s + 32) 8 w := by
  have h := savedFootprint (extent := extent) (w := w) s 4
  change AuthorizedAccess s extent (frame s + 32#64) 8 w at h
  exact h

omit placement streamPlacement in
theorem prefixFootprint {base : Val} {s : State} {extent : Nat} {event : Access}
    (member : event ∈ prefixTrace base s) {p n w} (access : (p,n,w) ∈ event.2) :
    AuthorizedAccess s extent p n w := by
  simp only [prefixTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at access
  · rcases access with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact saved0 s
    · exact saved1 s
  · rcases access with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact saved2 s
    · exact saved3 s

theorem nestedFootprint {base : Val} {s : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) {event : Access}
    (member : event ∈ Stream.ARM64.fullTrace (leaf base) (invoke base s) g)
    {p n w} (access : (p,n,w) ∈ event.2) :
    AuthorizedAccess s extent p n w := by
  have footprint := Stream.ARM64.footprint (nestedEntry e) member access
  rcases footprint with ⟨rfl, i, rfl⟩ | ⟨rfl, allowed⟩
  · left
    exact ⟨rfl, ⟨i.val, by have := i.isLt; omega⟩, by rw [Stream.ARM64.slot, invokeFrame]⟩
  · cases w
    · simp only [Bool.false_eq_true, if_false] at allowed
      change p = input (invoke base s) ∨ ∃ offset, offset + 8 ≤ extent ∧ offset % 8 = 0 ∧
        p = node (invoke base s) + BitVec.ofNat 64 offset at allowed
      rw [invokeInput, invokeNode] at allowed
      exact .inr ⟨rfl, allowed⟩
    · change p = Stream.ARM64.output (invoke base s) at allowed
      rw [invokeOutput] at allowed
      subst p
      exact saved4 s

theorem tailFootprint {base : Val} {s : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) {event : Access} (member : event ∈ suffixTrace base s g)
    {p n w} (access : (p,n,w) ∈ event.2) :
    AuthorizedAccess s extent p n w := by
  by_cases absent : live s g = 0
  · simp only [suffixTrace, suffixPath, absent, if_true, List.append_nil, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at access
    · rcases access with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
      · exact saved2 s
      · exact saved3 s
    · rcases access with ⟨rfl,rfl,rfl⟩
      exact saved4 s
    · rcases access with ⟨rfl,rfl,rfl⟩
      exact .inr ⟨rfl, rfl⟩
    · rcases access with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
      · exact saved0 s
      · exact saved1 s
  · have geo := liveOffset_geometry e.valid (wordAt s) (handle s) absent
    have atField (field : Nat) (aligned : field % 8 = 0) (fits : field + 8 ≤ Stream.stride) :
        AuthorizedAccess s extent (node s + BitVec.ofNat 64 (live s g + field)) 8 false := by
      change live s g % 8 = 0 ∧ live s g + Stream.stride ≤ extent at geo
      exact .inr ⟨rfl, .inr ⟨live s g + field, by have := geo.2; omega,
        by rw [Nat.add_mod, geo.1, aligned], rfl⟩⟩
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
    change (p, n, w) ∈ (match i with
      | 5 => [(frame s + 16, 8, false), (frame s + 24, 8, false)]
      | 6 => [(callOutput s, 8, false)]
      | 9 => [(node s + BitVec.ofNat 64 (live s g + kindField), 8, false)]
      | 12 => [(node s + BitVec.ofNat 64 (live s g + flagsField), 8, false)]
      | 15 => [(output s, 8, true)]
      | 17 => [(frame s, 8, false), (frame s + 8, 8, false)]
      | _ => []) at access
    split at access
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at access
    · rcases access with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
      · exact saved2 s
      · exact saved3 s
    · rcases access with ⟨rfl,rfl,rfl⟩
      exact saved4 s
    · rcases access with ⟨rfl,rfl,rfl⟩
      exact atField kindField (by decide) (by decide)
    · rcases access with ⟨rfl,rfl,rfl⟩
      exact atField flagsField (by decide) (by decide)
    · rcases access with ⟨rfl,rfl,rfl⟩
      exact .inr ⟨rfl, rfl⟩
    · rcases access with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
      · exact saved0 s
      · exact saved1 s

end Libp2p.AppStream.ARM64
