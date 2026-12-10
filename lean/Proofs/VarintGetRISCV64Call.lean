import Proofs.VarintGetRISCV64Execution

namespace Libp2p.VarintGet.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintPut.RISCV64 (patchWord patchByte patchWord_regs patchWord_mem_congr)

structure CallInput (p : Placement) (s : Machine) (base source extent output stop : Address)
    (bytes : List UInt8) : Prop where
  boundary : Boundary p s base source extent output stop (staged bytes).length
  image : ImageMapped (p.view s) base
  entry : atPC base 0 s
  sourceReg : s.regs.get? .x10 = some source
  extentReg : s.regs.get? .x11 = some extent
  outputReg : s.regs.get? .x12 = some output
  returnReg : s.regs.get? .x1 = some stop
  originalExtent : mappedBytes (p.view s) (extent + 8) 8 = BitVec.ofNat 64 bytes.length
  stagedExtent : mappedBytes (p.view s) extent 8 = BitVec.ofNat 64 (staged bytes).length
  readable : ∀ i : Fin (staged bytes).length,
    (p.view s).byteAt (source + BitVec.ofNat 64 i.val) = (staged bytes)[i].toBitVec
  fits : bytes.length < 2 ^ 64

def expectedWords (bytes : List UInt8) : OutputWords :=
  ((reference bytes).words.1.toBitVec, (reference bytes).words.2.toBitVec)

def resultMemory (p : Placement) (s : Machine) (output : Address) (bytes : List UInt8) :=
  let words := expectedWords bytes
  (patchWord (patchWord s (p.physical output) words.1) (p.physical (output + 8)) words.2).mem

def callAccesses (source extent output : Address) (bytes : List UInt8) : List Access :=
  [⟨extent + 8, 8, false⟩, ⟨extent, 8, false⟩] ++
    prefixAccesses source 0 (reads 9 (staged bytes)) ++
    [⟨output, 8, true⟩, ⟨output + 8, 8, true⟩]

set_option maxHeartbeats 500000 in
theorem entry_path {p : Placement} {s : Machine} {base source extent output stop : Address}
    {bytes : List UInt8} (call : CallInput p s base source extent output stop bytes) :
    ∃ events t, Path p base stop s t events ∧
      LoopInput p t base source output stop (staged bytes).length 0 bytes.length 0 (staged bytes) ∧
      events.length = 6 ∧ accesses events = [⟨extent + 8, 8, false⟩, ⟨extent, 8, false⟩] ∧
      fetches events = fetchTrace base [0, 1, 2, 3, 4, 5] := by
  let b := call.boundary
  let original := BitVec.ofNat 64 bytes.length
  let count := BitVec.ofNat 64 (staged bytes).length
  have start := Stable.refl p s
  have access₀ := original_access b start call.extentReg
  rw [call.originalExtent] at access₀
  let t₁ := registerStep base 0 s .x17 original
  have step₀ := register_path b start call.image 0 .x17 original rfl call.entry (retire0 base s original call.entry access₀)
  let ctx : Context p s s base := ⟨start, call.image⟩
  have ctx₁ : Context p s t₁ base := ctx.after step₀
  have pc₁ : atPC base 1 t₁ := packed_pc base 0 1 s .x17 original (by decide +kernel)
  have extent₁ : t₁.regs.get? .x11 = some extent :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans call.extentReg
  have access₁ := extent_access b ctx₁.stable extent₁
  rw [view_eq (p := p) step₀.memory, call.stagedExtent] at access₁
  let t₂ := registerStep base 1 t₁ .x11 count
  have step₁ := register_path b ctx₁.stable ctx₁.image 1 .x11 count rfl pc₁ (retire1 base t₁ count pc₁ access₁)
  have ctx₂ : Context p s t₂ base := ctx₁.after step₁
  have pc₂ : atPC base 2 t₂ := packed_pc base 1 2 t₁ .x11 count (by decide +kernel)
  let t₃ := registerStep base 2 t₂ .x13 0
  have step₂ := register_path b ctx₂.stable ctx₂.image 2 .x13 0 rfl pc₂ (retire2 base t₂ pc₂)
  have ctx₃ : Context p s t₃ base := ctx₂.after step₂
  have pc₃ : atPC base 3 t₃ := packed_pc base 2 3 t₂ .x13 0 (by decide +kernel)
  let t₄ := registerStep base 3 t₃ .x14 0
  have step₃ := register_path b ctx₃.stable ctx₃.image 3 .x14 0 rfl pc₃ (retire3 base t₃ pc₃)
  have ctx₄ : Context p s t₄ base := ctx₃.after step₃
  have pc₄ : atPC base 4 t₄ := packed_pc base 3 4 t₃ .x14 0 (by decide +kernel)
  let t₅ := registerStep base 4 t₄ .x15 0
  have step₄ := register_path b ctx₄.stable ctx₄.image 4 .x15 0 rfl pc₄ (retire4 base t₄ pc₄)
  have ctx₅ : Context p s t₅ base := ctx₄.after step₄
  have pc₅ : atPC base 5 t₅ := packed_pc base 4 5 t₄ .x15 0 (by decide +kernel)
  let t₆ := registerStep base 5 t₅ .x16 10
  have step₅ := register_path b ctx₅.stable ctx₅.image 5 .x16 10 rfl pc₅ (retire5 base t₅ pc₅)
  have path := step₀.append (step₁.append (step₂.append (step₃.append (step₄.append step₅))))
  have pc₆ : atPC base 6 t₆ := packed_pc base 5 6 t₅ .x16 10 (by decide +kernel)
  have ctx₆ : Context p s t₆ base := ctx.after path
  refine ⟨_, t₆, path, ⟨pc₆, ?_, ?_, ?_, ?_, ?_, ?_, register_read _ _ _ _ _ (by decide), ?_, ?_, ?_,
(Nat.zero_add _), ?_, call.fits, ?_⟩, rfl, ?_, rfl⟩
  · dsimp only [t₆, t₅, t₄, t₃, t₂, t₁]
    repeat rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact call.sourceReg
  · dsimp only [t₆, t₅, t₄, t₃, t₂]
    rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      register_other _ _ _ _ _ _ (by decide) (by decide) (by decide), register_read _ _ _ _ _ (by decide)]
  · exact (ctx₆.stable.1.registers .x12 rfl).trans call.outputReg
  · change t₆.regs.get? .x13 = some 0
    dsimp only [t₆, t₅, t₄, t₃]
    rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      register_other _ _ _ _ _ _ (by decide) (by decide) (by decide), register_read _ _ _ _ _ (by decide)]
  · change t₆.regs.get? .x14 = some 0
    dsimp only [t₆, t₅, t₄]
    rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      register_other _ _ _ _ _ _ (by decide) (by decide) (by decide), register_read _ _ _ _ _ (by decide)]
  · dsimp only [t₆, t₅]
    rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide), register_read _ _ _ _ _ (by decide)]
  · dsimp only [t₆, t₅, t₄, t₃, t₂, t₁]
    repeat rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact register_read _ _ _ _ _ (by decide)
  · exact (ctx₆.stable.1.registers .x1 rfl).trans call.returnReg
  · intro i
    rw [view_eq (p := p) path.memory, Nat.zero_add]
    exact call.readable i
  · rw [staged_length]
    exact Nat.min_le_left ..
  · rw [staged_length]
    exact Nat.min_le_right ..
  · change accesses [observe base 0 s, observe base 1 t₁, observe base 2 t₂, observe base 3 t₃,
        observe base 4 t₄, observe base 5 t₅] = _
    have o₀ : (observe base 0 s).access = some ⟨extent + 8, 8, false⟩ := by
      simp only [observe, dataAt, if_true, call.extentReg, Option.map_some]
    have o₁ : (observe base 1 t₁).access = some ⟨extent, 8, false⟩ := by
      simp only [observe, dataAt, show (1 : Index) ≠ 0 from by decide, if_false, if_true, extent₁,
        Option.map_some]
    simp only [accesses, List.filterMap_cons, List.filterMap_nil, o₀, o₁]
    rfl

theorem call_loop {p : Placement} {s : Machine} {base source extent output stop : Address}
    {bytes : List UInt8} (call : CallInput p s base source extent output stop bytes) :
    ∃ events final, Path p base stop s final events ∧
      Finish final base output stop (expectedWords bytes) ∧ events.length ≤ 128 ∧
      accesses events = [⟨extent + 8, 8, false⟩, ⟨extent, 8, false⟩] ++
        prefixAccesses source 0 (reads 9 (staged bytes)) ∧
      fetches events = fetchTrace base ([0, 1, 2, 3, 4, 5] ++ loopSites 9 bytes.length (staged bytes)) := by
  obtain ⟨pre, start, enters, loopInput, startBound, startTrace, startCode⟩ := entry_path call
  have ctx : Context p s start base := (Context.mk (Stable.refl p s) call.image).after enters
  obtain ⟨tail, final, runs, ready, loopBound, loopTrace, loopCode⟩ := execute_loop (staged bytes).length 9 0 bytes.length
    0 (staged bytes) start call.boundary ctx loopInput rfl
  rw [Nat.sub_zero, staged_reference] at ready
  refine ⟨pre ++ tail, final, enters.append runs, ready, ?_, ?_, ?_⟩
  · rw [List.length_append]
    omega
  · rw [accesses_append, startTrace, loopTrace]
  · rw [fetches_append, startCode, loopCode, fetchTrace_append]

theorem patchWord_outside (s : Machine) (physical value other : Address)
    (apart : ∀ i < 8, other ≠ physical + BitVec.ofNat 64 i) :
    (patchWord s physical value).mem[other.toNat]? = s.mem[other.toNat]? := by
  unfold patchWord
  generalize hx : List.range 8 = indices
  have valid : ∀ i ∈ indices, i < 8 := by rw [← hx]; simp
  clear hx
  induction indices generalizing s with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun j member => valid j (by simp [member]))]
    have neq : (physical + BitVec.ofNat 64 i).toNat ≠ other.toNat :=
      fun same => apart i (valid i (by simp)) (BitVec.eq_of_toNat_eq same).symm
    simp only [patchByte, Std.ExtHashMap.getElem?_insert, beq_iff_eq, neq, if_false]

theorem store_image {p : Placement} {initial s : Machine} {base source extent output stop : Address} {len : Nat}
    (b : Boundary p initial base source extent output stop len)
    (loaded : ImageMapped (p.view s) base) (second : Bool) (i : Index) (value : Address) :
    ImageMapped (p.view (storeStep base (p.physical (outputAddress output second)) value i s)) base := by
  intro j hi
  unfold Placement.view
  change ((patchWord (prepared base i s) (p.physical (outputAddress output second)) value).mem[
    (p.physical (base + BitVec.ofNat 64 j)).toNat]?).getD 0 = _
  rw [patchWord_outside _ _ _ _ (b.separateCode j hi second)]
  exact loaded j hi

theorem store_other (base physical value : Address) (index : Index) (s : Machine) (r : Register)
    (known : DataReg r) :
    (storeStep base physical value index s).regs.get? r = s.regs.get? r := by
  unfold storeStep
  rw [read_put_other _ _ _ _ known.1, patchWord_regs, prepared_other _ _ _ _ known.2]

theorem store_pc (base physical value : Address) (i j : Index) (s : Machine)
    (offset : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    atPC base j (storeStep base physical value i s) :=
  (read_put _ _ _).trans (congrArg some (sequential_next base i j offset))

theorem finish_path {p : Placement} {initial s : Machine} {base source extent output stop : Address}
    {len : Nat} (boundary : Boundary p initial base source extent output stop len)
    (ctx : Context p initial s base) (words : OutputWords) (finish : Finish s base output stop words) :
    ∃ events final, Run base stop s events final ∧ Stable p s final ∧
      final.regs.get? .PC = some stop ∧ final.regs.get? .x10 = some 0 ∧
      final.mem = (patchWord (patchWord s (p.physical output) words.1) (p.physical (output + 8)) words.2).mem ∧
      events.length = 4 ∧ accesses events = [⟨output, 8, true⟩, ⟨output + 8, 8, true⟩] ∧
      fetches events = fetchTrace base [28, 29, 30, 31] := by
  let t := storeStep base (p.physical output) words.1 28 s
  have first := retire28 base (p.physical output) words.1 s finish.pc finish.value
    (output_access boundary ctx.stable false words.1 finish.out)
  have pcT : atPC base 29 t := store_pc _ _ _ 28 29 _ (by decide +kernel)
  have stableT : Stable p s t := (Stable.refl p s).storeStep _ _ _ _ (boundary.ordinaryOutput false)
  have ctxT : Context p initial t base :=
    ⟨ctx.stable.trans stableT, store_image boundary ctx.image false 28 words.1⟩
  have outT : t.regs.get? .x12 = some output :=
    (store_other _ _ _ _ _ _ ⟨by decide, by decide⟩).trans finish.out
  have countT : t.regs.get? .x13 = some words.2 :=
    (store_other _ _ _ _ _ _ ⟨by decide, by decide⟩).trans finish.count
  let u := storeStep base (p.physical (output + 8)) words.2 29 t
  have second := retire29 base (p.physical (output + 8)) words.2 t pcT countT
    (output_access boundary ctxT.stable true words.2 outT)
  have pcU : atPC base 30 u := store_pc _ _ _ 29 30 _ (by decide +kernel)
  have stableU : Stable p s u := stableT.storeStep _ _ _ _ (boundary.ordinaryOutput true)
  have ctxU : Context p initial u base :=
    ⟨ctx.stable.trans stableU, store_image boundary ctxT.image true 29 words.2⟩
  let v := registerStep base 30 u .x10 0
  have status := retire30 base u pcU
  have pcV : atPC base 31 v := packed_pc base 30 31 u .x10 0 (by decide +kernel)
  have stableV : Stable p s v := stableU.registerStep _ _ .x10 _ rfl
  have ctxV : Context p initial v base := ⟨ctx.stable.trans stableV, memory_image rfl ctxU.image⟩
  have linkV : v.regs.get? .x1 = some stop := (stableV.1.registers .x1 rfl).trans finish.ret
  let final := branchStep base 31 v stop
  obtain ⟨compressed, landing, _⟩ := boundary.profile _ (ctxV.stable.prepare base 31)
  have last := retireReturn base stop v pcV linkV boundary.returnEven compressed landing
  have statusOut : final.regs.get? .x10 = some 0 :=
    (branch_other _ _ _ _ _ (by decide) (by decide)).trans (register_read _ _ _ _ _ (by decide))
  have mem : final.mem = (patchWord (patchWord s (p.physical output) words.1) (p.physical (output + 8)) words.2).mem :=
    patchWord_mem_congr _ _ _ _ (patchWord_mem_congr _ _ _ _ rfl)
  refine ⟨_, final, .next (observed boundary ctx.stable ctx.image 28 finish.pc first)
    (.next (observed boundary ctxT.stable ctxT.image 29 pcT second)
      (.next (observed boundary ctxU.stable ctxU.image 30 pcU status)
        (.next (observed boundary ctxV.stable ctxV.image 31 pcV last) (.done _)))),
    stableV.branchStep _ _ _, read_put _ _ _, statusOut, mem, rfl, ?_, rfl⟩
  have firstEvent : (observe base 28 s).access = some ⟨output, 8, true⟩ := by
    simp [observe, dataAt, finish.out]
  have secondEvent : (observe base 29 t).access = some ⟨output + 8, 8, true⟩ := by
    simp [observe, dataAt, outT]
  simp only [accesses, List.filterMap_cons, List.filterMap_nil, firstEvent, secondEvent]
  rfl

def OutputRegion (p : Placement) (out a : Address) : Prop :=
  ∃ second i, i < 8 ∧ a = p.physical (outputAddress out second) + BitVec.ofNat 64 i

theorem result_frame (p : Placement) (s : Machine) (out a : Address) (bytes : List UInt8)
    (apart : ¬OutputRegion p out a) : (resultMemory p s out bytes)[a.toNat]? = s.mem[a.toNat]? := by
  unfold resultMemory
  rw [patchWord_outside _ (p.physical (out + 8)) _ a (fun i hi h => apart ⟨true, i, hi, h⟩),
    patchWord_outside _ (p.physical out) _ a (fun i hi h => apart ⟨false, i, hi, h⟩)]

def callSites (bytes : List UInt8) : List Index :=
  ([0, 1, 2, 3, 4, 5] ++ loopSites 9 bytes.length (staged bytes)) ++ [28, 29, 30, 31]

theorem exact_call {p : Placement} {s : Machine} {base source extent output stop : Address}
    {bytes : List UInt8} (call : CallInput p s base source extent output stop bytes) :
    ∃ events final, Run base stop s events final ∧ Kept s final ∧
      final.regs.get? .PC = some stop ∧ final.regs.get? .x10 = some 0 ∧
      final.mem = resultMemory p s output bytes ∧
      (∀ a, ¬OutputRegion p output a → final.mem[a.toNat]? = s.mem[a.toNat]?) ∧
      events.length ≤ 132 ∧ accesses events = callAccesses source extent output bytes ∧
      fetches events = fetchTrace base (callSites bytes) := by
  obtain ⟨pre, t, path, ready, len, trace, code⟩ := call_loop call
  have ctx : Context p s t base := (Context.mk (Stable.refl p s) call.image).after path
  obtain ⟨tail, final, follow, stable, pc, status, mem, tailLen, tailTrace, tailCode⟩ :=
    finish_path call.boundary ctx (expectedWords bytes) ready
  have effect : final.mem = resultMemory p s output bytes := mem.trans
    (patchWord_mem_congr _ _ _ _ (patchWord_mem_congr _ _ _ _ path.memory))
  refine ⟨pre ++ tail, final, path.run.append follow, (path.stable.trans stable).1, pc, status, effect, ?_, ?_, ?_, ?_⟩
  · intro a outside
    rw [effect]
    exact result_frame p s output a bytes outside
  · rw [List.length_append]
    omega
  · rw [accesses_append, trace, tailTrace]
    rfl
  · rw [fetches_append, code, tailCode, callSites]
    simp only [fetchTrace_append]

#print axioms exact_call

end Libp2p.VarintGet.RISCV64
