import Proofs.AppStreamARM64Setup
import Proofs.AppStreamARM64Finish

namespace Libp2p.AppStream.ARM64

open Arm64
open MplexHeader (Disjoint Span subspan)
open MplexHeader.ARM64.Memory (Agree write64_canRead)
open Slot.ARM64 (x4 x5)
open VarintLength.ARM64 (ambient read64_after_write64 write8_perm)

variable [placement : Placement] [streamPlacement : Stream.ARM64.Placement]

set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000

theorem Retires.append {base : Val} {before after : List Access} {s t u : State}
    (first : Retires base before s t) (rest : Retires base after t u) :
    Retires base (before ++ after) s u := by
  induction first with
  | done => exact rest
  | next step _ ih => exact .next step (ih rest)

def outputTrace (base : Val) (s : State) : List Access :=
  [(site base 15, [(output s, 8, true)]), (site base 16, []),
   (site base 17, [(frame s, 8, false), (frame s + 8, 8, false)]), (site base 18, [])]

def filterTrace (base : Val) (s : State) (g : Geometry) : List Access :=
  [(site base 5, [(frame s + 16, 8, false), (frame s + 24, 8, false)]),
   (site base 6, [(callOutput s, 8, false)]), (site base 7, [])] ++
  (if live s g = 0 then [] else
    [(site base 8, []),
     (site base 9, [(node s + BitVec.ofNat 64 (live s g + kindField), 8, false)]),
     (site base 10, []), (site base 11, [])] ++
    (if wordAt s (live s g + kindField) = applicationKind then
      [(site base 12, [(node s + BitVec.ofNat 64 (live s g + flagsField), 8, false)]),
       (site base 13, [])] ++
      (if reported (wordAt s (live s g + flagsField)) then [] else [(site base 14, [])])
    else [(site base 14, [])]))

omit placement streamPlacement in
theorem filter_trace (base : Val) (s : State) (g : Geometry) :
    suffixTrace base s g = filterTrace base s g ++ outputTrace base s := by
  by_cases h0 : live s g = 0
  · simp [suffixTrace, suffixPath, filterTrace, outputTrace, h0]
  by_cases h1 : wordAt s (live s g + kindField) = applicationKind
  · by_cases h2 : reported (wordAt s (live s g + flagsField)) = true <;>
      simp [suffixTrace, suffixPath, filterTrace, outputTrace, h0, h1, h2]
  · simp [suffixTrace, suffixPath, filterTrace, outputTrace, h0, h1]

structure FilterSelected (base : Val) (s mid : State) (g : Geometry) (out : State) : Prop where
  run : Retires base (filterTrace base s g) mid out
  pc : out.pc = site base 15
  value : out.readReg64 x5 = result s g
  outPtr : out.readReg64 x4 = output s
  sp : out.sp = mid.sp
  status : out.status = mid.status
  mem : out.mem = mid.mem
  trace : out.trace = mid.trace
  ambient : ambient out = ambient mid
  regs : ∀ i : BitVec 5, 9 ≤ i.toNat → out.readReg64 (.gpr i) = mid.readReg64 (.gpr i)

omit placement streamPlacement in
private theorem preservedFilter (i : BitVec 5) (h : 9 ≤ i.toNat) :
    i ≠ 3#5 ∧ i ≠ 4#5 ∧ i ≠ 5#5 ∧ i ≠ 6#5 := by
  constructor
  · intro eq; subst i; contradiction
  constructor
  · intro eq; subst i; contradiction
  constructor
  · intro eq; subst i; contradiction
  · intro eq; subst i; contradiction

theorem selected {base : Val} {s mid : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) (called : NestedResult base s g mid) :
    ∃ out, FilterSelected base s mid g out := by
  have outcome : result s g = BitVec.ofNat 64 (visibleOffset (live s g) (wordAt s)) := rfl
  have initial := (Retires.next (resumeArgs e called)
    (.next (resumeOffset e called) (.next (testOffset e called) (.done _))))
  by_cases liveSlot : live s g = 0
  · let out := checkedOffset base s mid g
    have value : result s g = 0 := by
      simp [outcome, visibleOffset, liveSlot]
    refine ⟨out, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    · simpa only [filterTrace, liveSlot, if_true, List.append_nil] using initial
    · simp only [out, checkedOffset, liveSlot, if_true, State.setPC]
    · rw [value]
      change BitVec.ofNat 64 (live s g) = 0
      rw [liveSlot]
      rfl
    · intro i hi
      obtain ⟨a, b, c, _⟩ := preservedFilter i hi
      simp [out, checkedOffset, readOffset, restoreArgs, State.setPC, State.readReg64,
        RegFile.read, RegFile.write, a, b, c]
  · have next := Retires.next (formAddress e called liveSlot)
      (.next (readKind e called liveSlot) (.next (compareKind e called) (.next (branchKind e called) (.done _))))
    have ready := initial.append next
    have image := appImageAgree e.image (midAgree called e.appFrame)
    have running := called.status.trans e.running
    by_cases app : wordAt s (live s g + kindField) = applicationKind
    · have last := Retires.next (readFlags e called liveSlot app) (.next (branchFlags e called) (.done _))
      have ready := ready.append last
      by_cases report : reported (wordAt s (live s g + flagsField)) = true
      · let out := afterFlags base s mid g
        have value : result s g = BitVec.ofNat 64 (live s g) := by
          simp [outcome, visibleOffset, liveSlot, app, report]
        refine ⟨out, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
        · simpa only [filterTrace, if_neg liveSlot, if_pos app, if_pos report,
            List.append_nil, List.append_assoc] using ready
        · simp only [out, afterFlags, if_pos report, State.setPC]
        · exact value.symm
        · intro i hi
          obtain ⟨a, b, c, d⟩ := preservedFilter i hi
          simp [out, afterFlags, flagState, afterKind, comparedState, kindState, fieldState,
            readOffset, restoreArgs, State.setPC, State.readReg64, RegFile.read, RegFile.write, a, b, c, d]
      · let p := afterFlags base s mid g
        let out := { p with regs := p.regs.write 5#5 0, pc := site base 15 }
        have pc : p.pc = site base 14 := by simp only [p, afterFlags, if_neg report, State.setPC]
        have emit := noMatch (p := p) image running pc
        have value : result s g = 0 := by
          simp [outcome, visibleOffset, liveSlot, app, report]
        refine ⟨out, ?_, rfl, value.symm, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
        · simpa only [filterTrace, if_neg liveSlot, if_pos app, if_neg report,
            List.append_nil, List.append_assoc] using ready.append (.next emit (.done _))
        · intro i hi
          obtain ⟨a, b, c, d⟩ := preservedFilter i hi
          simp [out, p, afterFlags, flagState, afterKind, comparedState, kindState, fieldState,
            readOffset, restoreArgs, State.setPC, State.readReg64, RegFile.read, RegFile.write, a, b, c, d]
    · let p := afterKind base s mid g
      let out := { p with regs := p.regs.write 5#5 0, pc := site base 15 }
      have pc : p.pc = site base 14 := by simp only [p, afterKind, if_neg app, State.setPC]
      have emit := noMatch (p := p) image running pc
      have value : result s g = 0 := by
        simp [outcome, visibleOffset, liveSlot, app]
      refine ⟨out, ?_, rfl, value.symm, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
      · simpa only [filterTrace, if_neg liveSlot, if_neg app, List.append_assoc] using
          ready.append (.next emit (.done _))
      · intro i hi
        obtain ⟨a, b, c, d⟩ := preservedFilter i hi
        simp [out, p, afterKind, comparedState, kindState, fieldState,
          readOffset, restoreArgs, State.setPC, State.readReg64, RegFile.read, RegFile.write, a, b, c, d]

end Libp2p.AppStream.ARM64
