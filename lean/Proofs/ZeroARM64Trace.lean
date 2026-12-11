import Models.ZeroARM64Trace
import Proofs.ZeroARM64Frame

namespace Libp2p.Zero.ARM64

open Arm64

theorem Run.observe {base : Address} {sites : List Site} {s t : State}
    (run : Run base sites s t) : ∃ trace, Observed base sites trace s t := by
  induction run with
  | done => exact ⟨[], .done _⟩
  | step one _ ih =>
    obtain ⟨trace, rest⟩ := ih
    exact ⟨_ :: trace, .step one rest⟩

theorem Observed.fetches {base : Address} {sites : List Site} {s t : State}
    {trace : List Event} (observed : Observed base sites trace s t) :
    trace.map Prod.fst = sites.map (pcAt base) := by
  induction observed with
  | done => rfl
  | step one _ same =>
    cases one with
    | exec atPC _ _ => simp only [List.map_cons, atPC, same]

theorem Observed.deterministic {base : Address} {sites : List Site} {s t u : State}
    {trace other : List Event} (first : Observed base sites trace s t)
    (second : Observed base sites other s u) : trace = other ∧ t = u := by
  induction first generalizing other u with
  | done =>
    cases second
    exact ⟨rfl, rfl⟩
  | step one _ ih =>
    cases second with
    | step competing rest =>
      cases one
      cases competing
      obtain ⟨same, endState⟩ := ih rest
      exact ⟨congrArg _ same, endState⟩

theorem Run.events {base : Address} {sites : List Site} {s t : State}
    (run : Run base sites s t) : Observed base sites (events base sites s) s t := by
  induction run with
  | done => exact .done _
  | @step i rest u v final one _ ih =>
    cases one with
    | exec pc live fetched =>
      have made := Observed.step (StepAt.exec pc live fetched) ih
      change Observed base (i :: rest) ((u.pc, accessAt u i) :: Libp2p.Zero.ARM64.events base rest
        ((program base).evalInst instructions[i.val]! u)) u final
      rw [getElem!_pos instructions i.val i.isLt]
      exact made

theorem events_append {base : Address} {sites : List Site} {s t : State}
    (prefixRun : Run base sites s t) (tail : List Site) :
    events base (sites ++ tail) s = events base sites s ++ events base tail t := by
  induction prefixRun with
  | done => rfl
  | @step i rest u v final one _ ih =>
    cases one
    change (u.pc, accessAt u i) :: events base (rest ++ tail)
        ((program base).evalInst instructions[i.val]! u) =
      (u.pc, accessAt u i) :: (events base rest
        ((program base).evalInst instructions[i.val]! u) ++ events base tail final)
    rw [getElem!_pos instructions i.val i.isLt, ih]

theorem data_append (a b : List Event) : data (a ++ b) = data a ++ data b := by
  simp [data]

theorem byte_iteration_data (base : Address) (s : State) (nonzero : s.readReg64 .x4 ≠ 0#64) :
    data (events base (iteration false) s) = [⟨s.readReg64 .x1, 1, true⟩] := by
  change data ((s.pc, []) :: events base [18, 19, 20, 21]
    ((program base).evalInst instructions[17]! s)) = _
  rw [byteGuard, if_neg nonzero]
  change [] ++ [(⟨s.readReg64 .x1 + 0#64, 1, true⟩ : DataAccess)] ++ [] ++ [] ++ [] = _
  simp

theorem word_iteration_data (base : Address) (s : State) (enough : 8 ≤ (s.readReg64 .x4).toNat) :
    data (events base (iteration true) s) = [⟨s.readReg64 .x1, 8, true⟩] := by
  have guard := wordGuard base s
  dsimp only at guard
  rw [if_neg (Nat.not_lt.mpr enough)] at guard
  change data ((s.pc, []) :: (((program base).evalInst instructions[11]! s).pc, []) ::
    events base [13, 14, 15, 16]
      ((program base).evalInst instructions[12]! ((program base).evalInst instructions[11]! s))) = _
  rw [guard]
  change [] ++ [] ++ [(⟨s.readReg64 .x1 + 0#64, 8, true⟩ : DataAccess)] ++ [] ++ [] ++ [] = _
  simp

theorem repeat_data {wide : Bool} {base : Address} {s : State} (n : Nat)
    (image : ImageLoaded base s.mem) (live : s.status = .Running)
    (entry : s.pc = pcAt base (loopSite wide))
    (enough : width wide * n ≤ (s.readReg64 .x4).toNat)
    (allowed : CanStore wide base (s.readReg64 .x1) s.mem n) :
    data (events base ((List.replicate n (iteration wide)).flatten) s) =
      writes wide (s.readReg64 .x1) n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have first := allowed 0 (by omega)
    simp only [Nat.mul_zero, BitVec.add_zero] at first
    have oneEnough : width wide ≤ (s.readReg64 .x4).toNat := by
      rw [Nat.mul_succ] at enough
      omega
    obtain ⟨u, one, upc, memory, status, _, pointer, remaining⟩ :=
      pass image live entry oneEnough first.1 first.2
    have next : CanStore wide base (u.readReg64 .x1) u.mem n := by
      intro i small
      have off : u.readReg64 .x1 + BitVec.ofNat 64 (width wide * i) =
          s.readReg64 .x1 + BitVec.ofNat 64 (width wide * (i + 1)) := by
        rw [pointer, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ,
          Nat.add_comm (width wide)]
      dsimp only
      rw [off, memory, store_rights]
      exact allowed (i + 1) (by omega)
    have manyEnough : width wide * n ≤ (u.readReg64 .x4).toNat := by
      rw [remaining]
      rw [Nat.mul_succ] at enough
      omega
    have rest := ih (memory ▸ store_image wide image first.2) (status.trans live) upc manyEnough next
    change data (events base (iteration wide ++ (List.replicate n (iteration wide)).flatten) s) = _
    rw [events_append one, data_append, rest, pointer, writes]
    have head : data (events base (iteration wide) s) = [⟨s.readReg64 .x1, width wide, true⟩] := by
      cases wide
      · apply byte_iteration_data
        intro zero
        rw [zero] at oneEnough
        exact (by decide : ¬ width false ≤ (0#64).toNat) oneEnough
      · exact word_iteration_data base s oneEnough
    rw [head]
    rfl

theorem setup_data {base : Address} {s : State}
    (image : ImageLoaded base s.mem) (live : s.status = .Running)
    (entry : s.pc = pcAt base 0) (granted : readable s) :
    data (events base (setupSites (descriptor s)) s) =
      [⟨s.readReg64 .x0, 8, false⟩, ⟨s.readReg64 .x0 + 8#64, 8, false⟩] ++
        if (descriptor s).extent.toNat < (descriptor s).offset.toNat then [] else
          [⟨s.readReg64 .x0 + 16#64, 8, false⟩] := by
  let j := descriptor s
  have first := offsetGuard image live entry granted
  dsimp only at first
  unfold setupSites
  rw [events_append first, data_append]
  have firstData : data (events base [0, 1, 2, 3] s) =
      [⟨s.readReg64 .x0, 8, false⟩, ⟨s.readReg64 .x0 + 8#64, 8, false⟩] := by
    change [(⟨s.readReg64 .x0 + 0#64, 8, false⟩ : DataAccess),
      ⟨((program base).evalInst instructions[0]! s).readReg64 .x0 + 8#64, 8, false⟩] = _
    rw [load_extent base s granted.1]
    simp only [BitVec.add_zero]
    rfl
  rw [firstData]
  congr 1
  by_cases bad : j.extent.toNat < j.offset.toNat
  · simp only [show descriptor s = j by rfl, if_pos bad, events, data, List.flatMap_nil]
  · simp only [show descriptor s = j by rfl, if_neg bad]
    let u := (((s.writeReg64 .x2 j.extent).writeReg64 .x3 j.offset).setPState
      (Libp2p.VarintLength.ARM64.compareFlags j.extent j.offset)).setPC (pcAt base 4)
    change data (events base ([4, 5, 6, 7] ++ if valid j then [8, 9, 10] else []) u) = _
    have second := countGuard (s := u) image live rfl granted.2.2
    dsimp only at second
    rw [events_append second, data_append]
    have secondData : data (events base [4, 5, 6, 7] u) =
        [⟨s.readReg64 .x0 + 16#64, 8, false⟩] := by
      change [(⟨((program base).evalInst instructions[4]! u).readReg64 .x0 + 16#64, 8, false⟩ : DataAccess)] = _
      rfl
    rw [secondData]
    cases valid j <;> rfl

theorem finishBytes_data {base : Address} {s : State} (image : ImageLoaded base s.mem)
    (live : s.status = .Running) (entry : s.pc = pcAt base 17)
    (allowed : CanStore false base (s.readReg64 .x1) s.mem (s.readReg64 .x4).toNat) :
    data (events base (loopTrace false (s.readReg64 .x4).toNat) s) =
      writes false (s.readReg64 .x1) (s.readReg64 .x4).toNat := by
  let n := (s.readReg64 .x4).toNat
  have enough : width false * n ≤ n := by simp [width]
  obtain ⟨u, steps, _, _, _, _, _, _, _⟩ := repeatPass (wide := false) n image live entry enough allowed
  change data (events base ((List.replicate n (iteration false)).flatten ++ [17, 22, 23]) s) = _
  rw [events_append steps, data_append, repeat_data (wide := false) n image live entry enough allowed]
  change writes false (s.readReg64 .x1) n ++ [] = _
  exact List.append_nil _

theorem finishWords_data {base : Address} {s : State}
    (image : ImageLoaded base s.mem) (live : s.status = .Running) (entry : s.pc = pcAt base 11)
    (allowed : CanStore true base (s.readReg64 .x1) s.mem ((s.readReg64 .x4).toNat / 8))
    (tail : let n := (s.readReg64 .x4).toNat
      let words := n / 8
      CanStore false base (s.readReg64 .x1 + BitVec.ofNat 64 (8 * words))
        (storeMany true words s.mem (s.readReg64 .x1)) (n - words * 8)) :
    let n := (s.readReg64 .x4).toNat
    let words := n / 8
    data (events base (loopTrace true n) s) =
      writes true (s.readReg64 .x1) words ++
        writes false (s.readReg64 .x1 + BitVec.ofNat 64 (8 * words)) (n - words * 8) := by
  let n := (s.readReg64 .x4).toNat
  let words := n / 8
  have enough : width true * words ≤ n := by simp [width, words]; omega
  obtain ⟨u, steps, atLoop, memory, loaded, running, _, address, count⟩ :=
    repeatPass (wide := true) words image live entry enough allowed
  have short : (u.readReg64 .x4).toNat < 8 := by
    rw [count]
    change n - 8 * (n / 8) < 8
    omega
  let v := (u.setPState (Libp2p.VarintLength.ARM64.compareFlags (u.readReg64 .x4) 8)).setPC
    (pcAt base 17)
  have exit : Run base [11, 12] u v := wordExit loaded (running.trans live) atLoop short
  have left : (v.readReg64 .x4).toNat = n - words * 8 := by
    change (u.readReg64 .x4).toNat = _
    rw [count]
    change n - 8 * words = n - words * 8
    rw [Nat.mul_comm 8]
  have pointer : v.readReg64 .x1 = s.readReg64 .x1 + BitVec.ofNat 64 (8 * words) := address
  have permitted : CanStore false base (v.readReg64 .x1) v.mem (v.readReg64 .x4).toNat := by
    change CanStore false base (v.readReg64 .x1) u.mem (v.readReg64 .x4).toNat
    rwa [pointer, memory, left]
  have bytes := finishBytes_data (s := v) loaded (running.trans live) rfl permitted
  rw [left, pointer] at bytes
  change data (events base ((List.replicate (n - words * 8) (iteration false)).flatten ++ [17, 22, 23]) v) = _ at bytes
  simp only [loopTrace, if_true, List.append_assoc]
  change data (events base ((List.replicate words (iteration true)).flatten ++ ([11, 12] ++
    ((List.replicate (n - words * 8) (iteration false)).flatten ++ [17, 22, 23]))) s) = _
  rw [events_append steps, data_append, events_append exit, data_append,
    repeat_data (wide := true) words image live entry enough allowed, bytes]
  rfl

theorem call_data {base : Address} {s : State} (image : ImageLoaded base s.mem)
    (live : s.status = .Running) (entry : s.pc = pcAt base 0) (job : readable s)
    (state : valid (descriptor s) = true → writable base s) :
    data (events base (callTrace (descriptor s)) s) =
      callData (s.readReg64 .x0) (s.readReg64 .x1 + (descriptor s).offset) (descriptor s) := by
  let j := descriptor s
  let start := s.readReg64 .x1 + j.offset
  obtain ⟨u, front, memory, status, _, choice⟩ := prepare image live entry job
  have resident : ImageLoaded base u.mem := by rwa [memory]
  have running := status.trans live
  unfold callTrace
  rw [events_append front, data_append, setup_data image live entry job]
  simp only [callData, List.append_assoc, List.append_cancel_left_eq]
  change data (events base (if valid j then loopTrace (decide (j.offset &&& 7#64 = 0#64)) j.count.toNat
    else [24, 25]) u) = _
  by_cases good : valid j = true
  · have allowed := state good
    change ∀ off len, off + len ≤ j.count.toNat → s.mem.canWrite (start + BitVec.ofNat 64 off) len = true ∧ Separated base (start + BitVec.ofNat 64 off) len at allowed
    simp only [show descriptor s = j by rfl, good, if_true] at choice ⊢
    obtain ⟨pc, address, count⟩ := choice
    change u.readReg64 .x1 = start at address
    by_cases aligned : (j.offset &&& 7#64) = 0#64
    · have atWords : u.pc = pcAt base 11 := by simpa [aligned, loopSite] using pc
      have words : CanStore true base (u.readReg64 .x1) u.mem ((u.readReg64 .x4).toNat / 8) := by
        intro i hi
        rw [count] at hi
        dsimp only
        rw [address, memory]
        have bounded : 8 * i + 8 ≤ j.count.toNat := by omega
        exact allowed (8 * i) 8 bounded
      have tail : CanStore false base
          (u.readReg64 .x1 + BitVec.ofNat 64 (8 * ((u.readReg64 .x4).toNat / 8)))
          (storeMany true ((u.readReg64 .x4).toNat / 8) u.mem (u.readReg64 .x1))
          ((u.readReg64 .x4).toNat - (u.readReg64 .x4).toNat / 8 * 8) := by
        intro i hi
        rw [count] at hi
        dsimp only
        rw [count, address, BitVec.add_assoc, ← BitVec.ofNat_add, storeMany_rights, memory]
        have bounded : 8 * (j.count.toNat / 8) + i + 1 ≤ j.count.toNat := by omega
        simpa only [width, Bool.false_eq_true, if_false, Nat.one_mul] using
          allowed (8 * (j.count.toNat / 8) + i) 1 bounded
      have exactData := finishWords_data resident running atWords words tail
      dsimp only at exactData
      rw [count, address] at exactData
      simpa only [aligned, decide_true, if_true] using exactData
    · have atBytes : u.pc = pcAt base 17 := by simpa [aligned, loopSite] using pc
      have bytes : CanStore false base (u.readReg64 .x1) u.mem (u.readReg64 .x4).toNat := by
        intro i hi
        rw [count] at hi
        dsimp only
        rw [address, memory]
        have bounded : i + 1 ≤ j.count.toNat := by omega
        simpa only [width, Bool.false_eq_true, if_false, Nat.one_mul] using allowed i 1 bounded
      have exactData := finishBytes_data resident running atBytes bytes
      rw [count, address] at exactData
      simpa [aligned, writes, start] using exactData
  · simp only [show descriptor s = j by rfl, good]
    rfl

private theorem access_shape (s t : State) (i : Site) :
    (accessAt s i = [] ∧ accessAt t i = []) ∨
    ∃ a b, accessAt s i = [a] ∧ accessAt t i = [b] := by
  unfold accessAt
  split <;> first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨_, _, rfl, rfl⟩

theorem Observed.public {base : Address} {sites : List Site} {s t a b : State}
    {left right : List Event} (first : Observed base sites left s a)
    (second : Observed base sites right t b) (accesses : data left = data right) :
    left = right := by
  induction first generalizing right t b with
  | done => cases second; rfl
  | @step i rest events u v final step _ ih =>
    cases second with
    | @step _ _ other _ _ _ opposite tail =>
      have reads : accessAt u i ++ data events = accessAt t i ++ data other := accesses
      have atFirst : u.pc = pcAt base i := by cases step; assumption
      have atSecond : t.pc = pcAt base i := by cases opposite; assumption
      obtain empty | ⟨l, r, seenL, seenR⟩ := access_shape u t i
      · rw [empty.1, empty.2] at reads
        change data events = data other at reads
        rw [atFirst, atSecond, empty.1, empty.2, ih tail reads]
      · rw [seenL, seenR] at reads
        obtain ⟨same, rest⟩ := List.cons.inj reads
        rw [atFirst, atSecond, seenL, seenR, same, ih tail rest]

end Libp2p.Zero.ARM64
