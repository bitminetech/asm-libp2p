import Proofs.MsIsX86_64Steps

namespace Libp2p.MsIs.X86_64

open X86 Discv5.Baseline
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree readWord_disjoint)
open VarintPut.X86_64 (Observation)

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

theorem span_contains {r : Region} (fit : r.Valid) {a : Val} :
    Span r.base r.size a → r.Contains a := by
  rintro ⟨i, iLT, rfl⟩
  rcases r with ⟨base, size⟩
  change i < size at iLT
  change base.toNat + size ≤ 2^64 at fit
  change base.toNat ≤ (base + BitVec.ofNat 64 i).toNat ∧
    (base + BitVec.ofNat 64 i).toNat < base.toNat + size
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (show base.toNat + i < 2^64 by omega)]
  exact ⟨by omega, by omega⟩

theorem region_span {r : Region} {a : Val} (inside : r.Contains a) :
    Span r.base r.size a := by
  let i := a.toNat - r.base.toNat
  have bound : i ≤ a.toNat := Nat.sub_le _ _
  exact ⟨i, by unfold i Region.Contains at *; omega, by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64)]
    have h : r.base.toNat + i = a.toNat := by
      unfold i Region.Contains at *
      omega
    rw [h, Nat.mod_eq_of_lt a.isLt]⟩

theorem frame_valid {base : Val} {s : Cpu} (e : Entry base s) : (frame s).Valid := by
  change (s.regs.rsp - 80#64).toNat + 88 ≤ 2^64
  have lower : (80#64 : Val) ≤ s.regs.rsp := by apply BitVec.le_def.mpr; exact e.stackLower
  rw [show (s.regs.rsp - 80#64).toNat = s.regs.rsp.toNat - (80#64 : Val).toNat from
    BitVec.toNat_sub_of_le lower]
  change s.regs.rsp.toNat - 80 + 88 ≤ 2^64
  have := e.stackUpper
  omega

theorem codeAt {base : Val} {s : Cpu} (e : Entry base s) (i : Fin 21) :
    canonical (site base i.val) = true := by
  have atOffset : ∀ i : Fin 21, offsets[i.val]! < image.length := by decide +kernel
  let r : Region := ⟨base, image.length⟩
  have member : r ∈ codeRegions base := by simp [r, codeRegions]
  exact e.canonicalCode r member _ (span_contains (e.validCode r member)
    ⟨offsets[i.val]!, atOffset i, rfl⟩)

theorem resultDisjoint {base : Val} {s : Cpu} {r : Region} (e : Entry base s)
    (allowed : r ∈ [recordRegion s, countRegion s, rightRegion s] ++ codeRegions base)
    (fit : r.Valid) : Disjoint r.base r.size s.regs.rcx 8 := by
  intro a member out
  exact e.resultPrivate r allowed a (span_contains e.resultValid out) (span_contains fit member)

def lengthPath (s : Cpu) : Val :=
  if (count s).toNat ≤ maximumComparedBytes then 23 else 87

abbrev prefixPath : List (Fin 21) := [0, 1, 2, 3, 4]

inductive LocalRun (base : Val) : List Observation → Cpu → Cpu → Prop where
  | done (s : Cpu) : LocalRun base [] s s
  | next {s t u : Cpu} {o : Observation} {es : List Observation} :
      LocalStep base s t o → LocalRun base es t u → LocalRun base (o :: es) s u

theorem atSite {base : Val} {s t : Cpu} {o : Observation}
    (i : Fin 21) (loaded : HasImage base s.mem) (live : s.ms = none)
    (pc : s.rip = site base i.val)
    (effect : step instructions[i.val]! s = t)
    (observed : observe s instructions[i.val]! = o) : LocalStep base s t o := by
  subst t o
  exact .site i live pc (fetch_site base s i loaded pc)

theorem prefixRun {base : Val} {s : Cpu} (e : Entry base s) :
    ∃ t, LocalRun base ((List.range 5).map (wrapperObserve base s)) s t ∧
      t.regs = {s.regs with rsp := job s, r8 := count s} ∧ t.mem = clearResult s ∧
      t.rip = base + lengthPath s ∧ t.ms = none := by
  generalize h0 : step instructions[0]! s = a
  have e0 := subtractStack s e.live
  dsimp only at e0
  rw [h0] at e0
  generalize h1 : step instructions[1]! a = b
  have e1 : b.regs = {s.regs with rsp := job s, r8 := count s} ∧
      b.mem = s.mem ∧ b.rip = base + 7 ∧ b.ms = none := by
    rw [← h1]
    simpa [e0.1, e0.2.1, e0.2.2.1, e.pc, Regs.get, Regs.set, count, BitVec.add_assoc]
      using QClose.X86_64.load_word a e0.2.2.2 .r8 .rdx 0 3
  generalize h2 : step instructions[2]! b = c
  have e2 : c.regs = b.regs ∧ c.mem = clearResult s ∧ c.rip = base + 14 ∧ c.ms = none := by
    rw [← h2]
    simpa [e1.1, e1.2.1, e1.2.2.1, clearResult, BitVec.add_assoc] using zeroResult b e1.2.2.2
  generalize h3 : step instructions[3]! c = d
  have e3 : d.regs = c.regs ∧ d.mem = clearResult s ∧ d.rip = base + 21 ∧ d.ms = none ∧
      d.flags.cf = decide ((count s).toNat < maximumComparedBytes) ∧
      d.flags.zf = (count s == 128#64) := by
    rw [← h3]
    simpa [e2.1, e1.1, e2.2.1, e2.2.2.1, BitVec.add_assoc] using compareLength c e2.2.2.2
  have jumpCanonical : canonical (d.rip + 66#64) = true := by
    rw [e3.2.2.1, BitVec.add_assoc]
    exact codeAt e 18
  generalize h4 : step instructions[4]! d = t
  have e4 := branchLength d e3.2.2.2.1 jumpCanonical
  dsimp only at e4
  rw [h4] at e4
  have rip : t.rip = base + lengthPath s := by
    rw [e4.2.2.2, e3.2.2.2.2.1, e3.2.2.2.2.2, aboveMaximum, e3.2.2.1, lengthPath]
    by_cases h : (count s).toNat ≤ maximumComparedBytes
    · simp [h, show ¬ maximumComparedBytes < (count s).toNat by omega, BitVec.add_assoc]
    · simp [h, show maximumComparedBytes < (count s).toNat by omega, BitVec.add_assoc]
  have same : HasImage base (clearResult s) := by
    have member : (⟨base, image.length⟩ : Region) ∈ codeRegions base := by simp [codeRegions]
    have apart := resultDisjoint e (List.mem_append_right _ member) (e.validCode _ member)
    apply image_agree (loaded := e.wrapper)
    exact (show Agree s.mem s.mem base image.length from fun _ _ => rfl).writeWord apart
  refine ⟨t, ?_, ?_, e4.2.1.trans e3.2.1, rip, e4.2.2.1⟩
  · have s0 := atSite (o := wrapperObserve base s 0) 0 e.wrapper e.live
      (show s.rip = site base 0 by simpa [site, offsets] using e.pc) h0
      (by simp [observe, VarintPut.X86_64.observe, wrapperObserve, site, offsets, e.pc, instructions, sites, Fin.val_zero] <;> rfl)
    have s1 := atSite (o := wrapperObserve base s 1) 1
      (e0.2.1.symm ▸ e.wrapper) e0.2.2.2
      (show a.rip = site base 1 by simp [e0.2.2.1, e.pc, site, offsets]) h1
      (by simp [observe, VarintPut.X86_64.observe, wrapperObserve, site, offsets, e0.1,
        e0.2.2.1, e.pc, Ea.addr, Ea.offset, Regs.get, instructions, sites, Size.bytes])
    have s2 := atSite (o := wrapperObserve base s 2) 2
      (e1.2.1.symm ▸ e.wrapper) e1.2.2.2
      (show b.rip = site base 2 by simp [e1.2.2.1, site, offsets]) h2
      (by simp [observe, VarintPut.X86_64.observe, wrapperObserve, site, offsets, e1.1,
        e1.2.2.1, Ea.addr, Ea.offset, Regs.get, instructions, sites, Size.bytes])
    have s3 := atSite (o := wrapperObserve base s 3) 3
      (e2.2.1.symm ▸ same) e2.2.2.2
      (show c.rip = site base 3 by simp [e2.2.2.1, site, offsets]) h3
      (by simp [observe, VarintPut.X86_64.observe, wrapperObserve, site, offsets,
        e2.2.2.1, instructions, sites] <;> rfl)
    have s4 := atSite (o := wrapperObserve base s 4) 4
      (e3.2.1.symm ▸ same) e3.2.2.2.1
      (show d.rip = site base 4 by simp [e3.2.2.1, site, offsets]) h4
      (by simp [observe, VarintPut.X86_64.observe, wrapperObserve, site, offsets,
        e3.2.2.1, instructions, sites] <;> rfl)
    exact .next s0 (.next s1 (.next s2 (.next s3 (.next s4 (.done t)))))
  · exact e4.1.trans (e3.1.trans (e2.1.trans e1.1))

end Libp2p.MsIs.X86_64
