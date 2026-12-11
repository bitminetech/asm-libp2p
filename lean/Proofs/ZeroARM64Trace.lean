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

def data (trace : List Event) : List DataAccess := trace.flatMap Prod.snd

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

def writes (wide : Bool) (start : Address) : Nat → List DataAccess
  | 0 => []
  | n + 1 => ⟨start, width wide, true⟩ ::
      writes wide (start + BitVec.ofNat 64 (width wide)) n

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

end Libp2p.Zero.ARM64
