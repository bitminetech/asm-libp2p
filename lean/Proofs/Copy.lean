import Models.Copy

namespace Libp2p.Copy

theorem earlier_write_ne_later_read (source destination count i j : Nat)
    (safe : ForwardSafe source destination count) (before : i < j) (inCopy : j < count) :
    destination + i ≠ source + j := by
  unfold ForwardSafe at safe
  rcases safe with lower | separate <;> omega

theorem loop_refines (source destination index left : Nat) (memory : Memory)
    (safe : ForwardSafe source destination (index + left)) (address : Nat) :
    loop source destination index left memory address =
      if Within (destination + index) left address then
        memory (source + (address - destination))
      else memory address := by
  induction left generalizing index memory with
  | zero =>
    have outside : ¬ Within (destination + index) 0 address := by simp [Within]
    simp [loop, outside]
  | succ left ih =>
    have sameTotal : index + (left + 1) = (index + 1) + left := by omega
    have nextSafe : ForwardSafe source destination ((index + 1) + left) := sameTotal ▸ safe
    rw [loop, ih (index + 1) _ nextSafe]
    by_cases first : address = destination + index
    · subst address
      have here : Within (destination + index) (left + 1) (destination + index) := by
        constructor <;> omega
      have outside : ¬ Within (destination + (index + 1)) left (destination + index) := by
        unfold Within; omega
      rw [if_neg outside, if_pos here]
      simp [put]
    · by_cases tail : Within (destination + (index + 1)) left address
      · have inside : Within (destination + index) (left + 1) address := by
          unfold Within at tail ⊢
          omega
        rw [if_pos tail, if_pos inside]
        apply if_neg
        have atRead := earlier_write_ne_later_read source destination (index + (left + 1))
          index (address - destination) safe (by unfold Within at tail; omega)
          (by unfold Within at tail; omega)
        exact Ne.symm atRead
      · have outside : ¬ Within (destination + index) (left + 1) address := by
          unfold Within at tail ⊢
          omega
        rw [if_neg tail, if_neg outside]
        exact if_neg first

theorem loop_reference (memory : Memory) (source destination count : Nat)
    (safe : ForwardSafe source destination count) :
    loop source destination 0 count memory = reference memory source destination count := by
  funext a
  simpa only [Nat.zero_add, Nat.add_zero, reference] using
    loop_refines source destination 0 count memory (by simpa using safe) a

theorem copied_list (memory : Memory) (source destination count : Nat)
    (safe : ForwardSafe source destination count) :
    snapshot (loop source destination 0 count memory) destination count = snapshot memory source count := by
  rw [loop_reference _ _ _ _ safe]
  unfold snapshot
  apply List.map_congr_left
  intro index member
  have bound := List.mem_range.mp member
  have inside : Within destination count (destination + index) := by
    unfold Within
    omega
  simp [reference, inside]

end Libp2p.Copy

namespace Libp2p.Copy

structure Layout (job : Job) (source state : Nat) : Prop where
  sourceAligned : source % 8 = 0
  stateAligned : state % 8 = 0
  sourceAddressable : source + job.sourceExtent < 2^64
  stateAddressable : state + job.stateExtent < 2^64
  disjoint : source + job.sourceExtent ≤ state ∨ state + job.stateExtent ≤ source ∨
    job.sourceExtent = 0

theorem withinExtent_eq (offset count extent : Nat) :
    withinExtent offset count extent = true ↔ offset + count ≤ extent := by
  unfold withinExtent
  simp only [decide_eq_true_eq]
  omega

theorem resolved_bounds (job : Job) (source state : Nat) (range : Range)
    (layout : Layout job source state) (resolved : resolve job source state = some range) :
    ForwardSafe range.source range.destination range.count ∧
      (∀ i, i < range.count → Within state job.stateExtent (range.destination + i)) ∧
      (∀ i, i < range.count →
        if job.mode = 0 then Within source job.sourceExtent (range.source + i)
        else Within state job.stateExtent (range.source + i)) := by
  by_cases dest : withinExtent job.destinationOffset job.count job.stateExtent = true
  · have destFit := (withinExtent_eq ..).mp dest
    by_cases external : job.mode = 0
    · by_cases src : withinExtent job.sourceOffset job.count job.sourceExtent = true
      · have sourceFit := (withinExtent_eq ..).mp src
        simp [resolve, dest, external, src] at resolved
        subst range
        dsimp only
        refine ⟨?_, ?_, ?_⟩
        · unfold ForwardSafe
          rcases layout.disjoint with prior | after | empty <;> omega
        · intro i bound
          simp only [Within]
          omega
        · intro i bound
          simp only [external, if_true, Within]
          omega
      · simp [resolve, dest, external, src] at resolved
    · have same : job.mode = 1 ∧ job.sourceExtent = 0 ∧
          (job.destinationOffset ≤ job.sourceOffset ∨ job.sourceOffset + job.count ≤ job.destinationOffset) := by
        by_cases allowed : job.mode = 1 ∧ job.sourceExtent = 0 ∧
            (job.destinationOffset ≤ job.sourceOffset ∨ job.sourceOffset + job.count ≤ job.destinationOffset)
        · exact allowed
        · simp [resolve, dest, external, allowed] at resolved
      by_cases src : withinExtent job.sourceOffset job.count job.stateExtent = true
      · have sourceFit := (withinExtent_eq ..).mp src
        simp [resolve, dest, same, src] at resolved
        subst range
        dsimp only
        obtain ⟨_, _, ordered⟩ := same
        refine ⟨?_, ?_, ?_⟩
        · unfold ForwardSafe
          rcases ordered with lower | disjoint <;> omega
        · intro i bound
          simp only [Within]
          omega
        · intro i bound
          simp only [external, if_false, Within]
          omega
      · simp [resolve, dest, same, src] at resolved
  · simp [resolve, dest] at resolved

theorem rejected_unchanged (memory : Memory) (job : Job) (source state : Nat)
    (rejected : resolve job source state = none) :
    runJob memory job source state = (failureStatus job, memory) := by
  simp [runJob, rejected]

end Libp2p.Copy

namespace Libp2p.Copy

theorem chunkTrace_size (source destination index chunk left : Nat) :
    (chunkTrace source destination index chunk left).length = 2 * left := by
  induction left generalizing index with
  | zero => rfl
  | succ left ih =>
    simp only [chunkTrace, List.length_cons, ih]
    omega

theorem chunkTrace_accessible (source destination index chunk left sourceExtent stateExtent : Nat)
    (sourceRoom : index + left * chunk ≤ sourceExtent)
    (stateRoom : index + left * chunk ≤ stateExtent) :
    ∀ access ∈ chunkTrace source destination index chunk left,
      ∀ j, j < access.width →
      match access.direction with
      | .read => Within source sourceExtent (access.address + j)
      | .write => Within destination stateExtent (access.address + j) := by
  induction left generalizing index with
  | zero => simp [chunkTrace]
  | succ left ih =>
    intro access member j inside
    simp only [chunkTrace, List.mem_cons] at member
    rw [Nat.succ_mul] at sourceRoom stateRoom
    rcases member with rfl | rfl | later
    · change Within source sourceExtent (source + index + j)
      change j < chunk at inside
      unfold Within
      omega
    · change Within destination stateExtent (destination + index + j)
      change j < chunk at inside
      unfold Within
      omega
    · exact ih (index + chunk) (by omega) (by omega) access later j inside

theorem loop_append (source destination index first tail : Nat) (memory : Memory) :
    loop source destination index (first + tail) memory =
      loop source destination (index + first) tail (loop source destination index first memory) := by
  induction first generalizing index memory with
  | zero => simp [loop]
  | succ first ih =>
    have rearranged : first + 1 + tail = first + tail + 1 := by omega
    rw [rearranged]
    simp only [loop, ih]
    have offset : index + 1 + first = index + (first + 1) := by omega
    rw [offset]

theorem single_chunk (source destination index width : Nat) (memory : Memory)
    (safe : ForwardSafe source destination (index + width)) :
    loop source destination index width memory =
      reference memory (source + index) (destination + index) width := by
  funext a
  rw [loop_refines source destination index width memory safe]
  unfold reference
  by_cases inside : Within (destination + index) width a
  · rw [if_pos inside, if_pos inside]
    have offset : source + (a - destination) =
        source + index + (a - (destination + index)) := by
      unfold Within at inside
      omega
    rw [offset]
  · rw [if_neg inside, if_neg inside]

theorem chunkLoop_refines (source destination index width left : Nat) (memory : Memory)
    (safe : ForwardSafe source destination (index + left * width)) :
    chunkLoop source destination index width left memory =
      loop source destination index (left * width) memory := by
  induction left generalizing index memory with
  | zero => simp [chunkLoop, loop]
  | succ left ih =>
    have arithmetic : (left + 1) * width = width + left * width := by
      rw [Nat.succ_mul, Nat.add_comm]
    rw [arithmetic] at safe ⊢
    have nextSafe : ForwardSafe source destination ((index + width) + left * width) := by
      rw [Nat.add_assoc]
      exact safe
    have firstSafe : ForwardSafe source destination (index + width) := by
      unfold ForwardSafe at safe ⊢
      rcases safe with lower | separate <;> omega
    rw [chunkLoop, ih (index + width) _ nextSafe, loop_append,
      single_chunk source destination index width memory firstSafe]

end Libp2p.Copy

namespace Libp2p.Copy

private theorem subtraction_nat (a b : Word) (ordered : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  have sum : a = BitVec.ofNat 64 (a.toNat - b.toNat) + b := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have bound := a.isLt; omega : a.toNat - b.toNat < 2^64),
      Nat.sub_add_cancel ordered]
    exact (Nat.mod_eq_of_lt a.isLt).symm
  have difference : a - b = BitVec.ofNat 64 (a.toNat - b.toNat) := by
    calc
      a - b = (BitVec.ofNat 64 (a.toNat - b.toNat) + b) - b :=
        congrArg (fun x => x - b) sum
      _ = _ := BitVec.add_sub_cancel _ _
  rw [difference, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by have bound := a.isLt; omega)

theorem machineRoom_exact (offset count extent : Word) :
    machineRoom offset count extent = withinExtent offset.toNat count.toNat extent.toNat := by
  unfold machineRoom withinExtent
  by_cases ordered : offset.toNat ≤ extent.toNat
  · rw [subtraction_nat _ _ ordered]
    simp [ordered]
  · simp [ordered]

theorem machineForwardSafe_exact (src dst count : Word) :
    machineForwardSafe src dst count = decide (ForwardSafe src.toNat dst.toNat count.toNat) := by
  unfold machineForwardSafe ForwardSafe
  by_cases descending : dst.toNat ≤ src.toNat
  · simp [descending]
  · rw [subtraction_nat _ _ (by omega)]
    apply Bool.eq_iff_iff.mpr
    simp only [descending, decide_false, Bool.false_or, decide_eq_true_eq, false_or]
    omega

end Libp2p.Copy

namespace Libp2p.Copy

theorem wordPlan_exact (job : WordJob) (source state : Word) :
    wordPlan job source state =
      match resolve job.toJob source.toNat state.toNat with
      | none => (failureStatus job.toJob, none)
      | some r => (0, some (BitVec.ofNat 64 r.source, BitVec.ofNat 64 r.destination, BitVec.ofNat 64 r.count)) := by
  have mz : job.mode = 0 ↔ job.mode.toNat = 0 := by
    rw [← BitVec.toNat_inj]; rfl
  have mo : job.mode = 1 ↔ job.mode.toNat = 1 := by
    rw [← BitVec.toNat_inj]; rfl
  have sz : job.sourceExtent = 0 ↔ job.sourceExtent.toNat = 0 := by
    rw [← BitVec.toNat_inj]; rfl
  have safe : machineForwardSafe job.sourceOffset job.destinationOffset job.count = true ↔
      ForwardSafe job.sourceOffset.toNat job.destinationOffset.toNat job.count.toNat := by
    simp [machineForwardSafe_exact, ForwardSafe]
  by_cases dst : withinExtent job.destinationOffset.toNat job.count.toNat job.stateExtent.toNat = true
  · by_cases mode : job.mode = 0
    · by_cases src : withinExtent job.sourceOffset.toNat job.count.toNat job.sourceExtent.toNat = true <;>
        simp [wordPlan, resolve, failureStatus, validMode, WordJob.toJob, machineRoom_exact,
          mode, dst, src, BitVec.ofNat_add]
    · have notZero := (not_congr mz).mp mode
      by_cases valid : job.mode.toNat = 1 ∧ job.sourceExtent.toNat = 0 ∧
          ForwardSafe job.sourceOffset.toNat job.destinationOffset.toNat job.count.toNat
      · obtain ⟨one, empty, order⟩ := valid
        by_cases src : withinExtent job.sourceOffset.toNat job.count.toNat job.stateExtent.toNat = true <;>
          simp [wordPlan, resolve, failureStatus, validMode, WordJob.toJob, machineRoom_exact,
            dst, mo.mpr one, sz.mpr empty,
            show _ from order, safe.mpr order, src, BitVec.ofNat_add]
      · have invalid : job.mode ≠ 1 ∨ job.sourceExtent ≠ 0 ∨
            (!machineForwardSafe job.sourceOffset job.destinationOffset job.count) = true := by
          by_cases one : job.mode = 1
          · by_cases empty : job.sourceExtent = 0
            · have unordered : ¬ForwardSafe job.sourceOffset.toNat job.destinationOffset.toNat job.count.toNat :=
                fun order => valid ⟨mo.mp one, sz.mp empty, order⟩
              exact Or.inr (Or.inr (by simpa using (not_congr safe).mpr unordered))
            · exact Or.inr (Or.inl empty)
          · exact Or.inl one
        have rejected : job.mode ≠ 0#64 := mode
        have invalidMode : job.mode ≠ 1#64 ∨ job.sourceExtent ≠ 0#64 ∨
            machineForwardSafe job.sourceOffset job.destinationOffset job.count = false := by
          simpa using invalid
        simp [wordPlan, resolve, failureStatus, validMode, WordJob.toJob, machineRoom_exact,
          notZero, dst, show ¬(_ ∧ _ ∧ _) from valid]
        rw [if_neg rejected, if_pos invalidMode]
  · simp [wordPlan, resolve, failureStatus, WordJob.toJob, machineRoom_exact, dst]

end Libp2p.Copy

namespace Libp2p.Copy

private theorem wideCount_bound (wide : Bool) (count : Nat) : 8 * wideCount wide count ≤ count := by
  cases wide <;> simp [wideCount]
  omega

theorem payloadCopy_exact (wide : Bool) (m : Memory) (source destination count : Nat)
    (safe : ForwardSafe source destination count) :
    payloadCopy wide m source destination count = reference m source destination count := by
  dsimp only [payloadCopy]
  have fit := wideCount_bound wide count
  have wordSafe : ForwardSafe source destination (0 + wideCount wide count * 8) := by
    unfold ForwardSafe at *
    omega
  have tailSafe :
      ForwardSafe source destination (8 * wideCount wide count + (count - 8 * wideCount wide count) * 1) := by
    simpa [Nat.add_sub_of_le fit] using safe
  rw [chunkLoop_refines _ _ _ _ _ _ wordSafe, chunkLoop_refines _ _ _ _ _ _ tailSafe]
  simp only [Nat.mul_one]
  rw [show 8 * wideCount wide count = 0 + wideCount wide count * 8 by omega]
  rw [← loop_append]
  rw [show wideCount wide count * 8 + (count - (0 + wideCount wide count * 8)) = count by omega]
  exact loop_reference m source destination count safe

theorem payloadTrace_accessible (wide : Bool) (source destination count sourceExtent stateExtent : Nat)
    (sourceRoom : count ≤ sourceExtent) (stateRoom : count ≤ stateExtent) :
    ∀ access ∈ payloadTrace wide source destination count,
      ∀ j, j < access.width →
      match access.direction with
      | .read => Within source sourceExtent (access.address + j)
      | .write => Within destination stateExtent (access.address + j) := by
  intro access member
  have fit := wideCount_bound wide count
  rcases List.mem_append.mp member with head | tail
  · exact chunkTrace_accessible _ _ _ _ _ _ _ (by omega) (by omega) access head
  · exact chunkTrace_accessible _ _ _ _ _ _ _ (by omega) (by omega) access tail

theorem payloadTrace_bound (wide : Bool) (source destination count : Nat) :
    (payloadTrace wide source destination count).length ≤ 2 * count := by
  have fit := wideCount_bound wide count
  simp only [payloadTrace, List.length_append, chunkTrace_size]
  omega

end Libp2p.Copy

namespace Libp2p.Copy

/-- Every staging call succeeds using only the initialized prefix of each
eight-byte temporary. The caller publishes exactly this prefix. -/
theorem staged_chunk (remaining source state : Nat) (m : Memory) :
    let n := min 8 remaining
    let stage : Job := ⟨0, n, n, 0, 0, n⟩
    runJob m stage source state = (0, reference m source state n) ∧ n ≤ remaining ∧ n ≤ 8 := by
  dsimp only
  simp [runJob, resolve, withinExtent]
  exact ⟨Nat.min_le_right _ _, Nat.min_le_left _ _⟩

end Libp2p.Copy

namespace Libp2p.Copy

theorem peer_commute_reference (m : Memory) (source destination count : Nat)
    (w : PeerWrite) (src : ¬Within source count w.1) (dst : ¬Within destination count w.1) :
    reference (put m w.1 w.2) source destination count =
      put (reference m source destination count) w.1 w.2 := by
  funext address
  by_cases inside : Within destination count address
  · have a : address ≠ w.1 := by
      intro e
      exact dst (e ▸ inside)
    have b : source + (address - destination) ≠ w.1 := by
      intro e
      apply src
      rw [← e]
      unfold Within at *
      omega
    simp [reference, put, a, b]
  · by_cases same : address = w.1 <;> simp [reference, put, same, inside, dst]

theorem peers_commute_reference (m : Memory) (source destination count : Nat)
    (writes : List PeerWrite) (safe : Away source destination count writes) :
    reference (applyWrites writes m) source destination count =
      applyWrites writes (reference m source destination count) := by
  induction writes generalizing m with
  | nil => rfl
  | cons w tail ih =>
    have head := safe w List.mem_cons_self
    have rest : Away source destination count tail :=
      fun write member => safe write (List.mem_cons_of_mem _ member)
    change reference (applyWrites tail (put m w.1 w.2)) source destination count =
      applyWrites tail (put (reference m source destination count) w.1 w.2)
    rw [ih _ rest, peer_commute_reference _ _ _ _ _ head.1 head.2]

theorem applyWrites_append (m : Memory) (first tail : List PeerWrite) :
    applyWrites (first ++ tail) m = applyWrites tail (applyWrites first m) :=
  List.foldl_append ..

theorem interleaved_result {m final : Memory} {source destination index left : Nat}
    {schedule : List (List PeerWrite)} (run : ByteInterleaving source destination index left schedule m final)
    (safe : ForwardSafe source destination (index + left))
    (away : Away (source + index) (destination + index) left schedule.flatten) :
    final = applyWrites schedule.flatten (loop source destination index left m) := by
  induction run with
  | done index writes m => simp [loop]
  | @next index left writes tail m final steps ih =>
    have room : index + 1 + left = index + (left + 1) := by omega
    have awayTail : Away (source + (index + 1)) (destination + (index + 1)) left tail.flatten := by
      intro w mem
      obtain ⟨hs, hd⟩ := away w (by simp [List.mem_append, mem])
      unfold Within at *
      constructor <;> omega
    have result := ih (by rwa [room]) awayTail
    have writesAway : Away (source + index) (destination + index) (left + 1) writes := by
      intro w mem
      exact away w (by simp [List.mem_append, mem])
    change final = applyWrites (writes ++ tail.flatten) (loop source destination index (left + 1) m)
    rw [applyWrites_append, result]
    have joined : loop source destination (index + 1) left
        (let next := applyWrites writes m
         put next (destination + index) (next (source + index))) =
        applyWrites writes (loop source destination index (left + 1) m) := by
      change loop source destination index (left + 1) (applyWrites writes m) = _
      rw [single_chunk _ _ _ _ _ safe, single_chunk _ _ _ _ _ safe]
      exact peers_commute_reference _ _ _ _ _ writesAway
    rw [joined]

end Libp2p.Copy

namespace Libp2p.Copy

theorem observe_after_peers (m : Memory) (source count : Nat) (writes : List PeerWrite)
    (apart : ∀ write ∈ writes, ¬Within source count write.1) :
    snapshot (applyWrites writes m) source count = snapshot m source count := by
  induction writes generalizing m with
  | nil => rfl
  | cons write tail ih =>
    change snapshot (applyWrites tail (put m write.1 write.2)) source count = _
    rw [ih _ (fun w member => apart w (List.mem_cons_of_mem _ member))]
    unfold snapshot
    apply List.map_congr_left
    intro index member
    have bound := List.mem_range.mp member
    have ne : source + index ≠ write.1 := by
      intro e
      apply apart write List.mem_cons_self
      rw [← e]
      unfold Within
      omega
    simp [put, ne]

theorem finite_peer_snapshot {m final : Memory} {source destination count : Nat}
    {schedule : List (List PeerWrite)} (run : ByteInterleaving source destination 0 count schedule m final)
    (safe : ForwardSafe source destination count)
    (away : Away source destination count schedule.flatten) :
    final = applyWrites schedule.flatten (reference m source destination count) := by
  have runEffect := interleaved_result run (by simpa using safe) (by simpa using away)
  rw [runEffect, loop_reference _ _ _ _ safe]

end Libp2p.Copy
