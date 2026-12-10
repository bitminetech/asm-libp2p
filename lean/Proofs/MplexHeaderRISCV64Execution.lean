import Proofs.MplexHeaderRISCV64Boundary

namespace Libp2p.MplexHeader.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (Machine address_offset region_contains_offset)

def physicalApart (p : Placement) (left right : Region) : Prop :=
  ∀ a, left.Contains a → ∀ b, right.Contains b → p.physical a ≠ p.physical b

def inputRegion (input : Address) : Region := ⟨input, 16⟩
def outputRegion (out : Address) : Region := ⟨out, 48⟩
def privateStack (sp : Address) : Address := sp + (-32#64)
def stackRegion (sp : Address) : Region := ⟨privateStack sp, 32⟩
def wrapperRegion (base : Address) : Region := ⟨base, executableExtent⟩
def writerRegion (base : Address) : Region := ⟨writer base, VarintPut.RISCV64.executableExtent⟩

structure Entry (p : Placement) (s : Machine) (base input out sp target : Address) : Prop where
  boundary : Boundary p s base [inputRegion input] (stackRegion sp) (outputRegion out)
  pc : s.regs.get? .PC = some (sitePC base 0)
  inputPtr : s.regs.get? .x10 = some input
  outputPtr : s.regs.get? .x11 = some out
  stackPtr : s.regs.get? .x2 = some sp
  link : s.regs.get? .x1 = some target
  codeValid : (wrapperRegion base).Valid
  writerValid : (writerRegion base).Valid
  inputValid : (inputRegion input).Valid
  outputValid : (outputRegion out).Valid
  stackValid : (stackRegion sp).Valid
  loaded : ImageMapped (p.view s) base
  writerLoaded : VarintPut.RISCV64.ImageMapped (p.view s) (writer base)
  wrapperAligned : base.toNat % 2 = 0
  writerAligned : (writer base).toNat % 2 = 0
  writerTarget : Sail.BitVec.access (writer base) 0 = 0#1
  inputAligned : input.toNat % 8 = 0
  outputAligned : out.toNat % 8 = 0
  stackAligned : sp.toNat % 16 = 0
  targetAligned : Sail.BitVec.access target 0 = 0#1
  stackInput : physicalApart p (stackRegion sp) (inputRegion input)
  stackOutput : physicalApart p (stackRegion sp) (outputRegion out)
  stackCode : physicalApart p (stackRegion sp) (wrapperRegion base)
  stackWriter : physicalApart p (stackRegion sp) (writerRegion base)
  outputCode : physicalApart p (outputRegion out) (wrapperRegion base)
  inputOutput : physicalApart p (inputRegion input) (outputRegion out)
  stackUnique : ∀ a b, (stackRegion sp).Contains a → (stackRegion sp).Contains b →
    p.physical a = p.physical b → a = b
  firstContinuation : Sail.BitVec.access (sequential base 4) 0 = 0#1
  secondContinuation : Sail.BitVec.access (sequential base 9) 0 = 0#1
  firstOutside : ∀ site ∈ VarintPut.RISCV64.sites,
    writer base + BitVec.ofNat 64 site.offset ≠ sequential base 4
  secondOutside : ∀ site ∈ VarintPut.RISCV64.sites,
    writer base + BitVec.ofNat 64 site.offset ≠ sequential base 9

theorem read_link (s : Machine) (target : Address) (link : s.regs.get? .x1 = some target) :
    (rX_bits (.Regidx 1)).run s = .ok target s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x1 target link]

theorem read_input (s : Machine) (input : Address) (pointer : s.regs.get? .x10 = some input) :
    (rX_bits (.Regidx 10)).run s = .ok input s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x10 input pointer]

theorem read_output (s : Machine) (out : Address) (pointer : s.regs.get? .x11 = some out) :
    (rX_bits (.Regidx 11)).run s = .ok out s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 out pointer]

theorem inside_region {r : Region} (valid : r.Valid) {offset width : Nat}
    (bound : offset + width ≤ r.size) : Span r (r.base + BitVec.ofNat 64 offset) width := by
  intro i hi
  rw [address_offset]
  exact region_contains_offset r valid _ (by omega)

theorem stack_alignment {sp : Address} (aligned : sp.toNat % 16 = 0) :
    (privateStack sp).toNat % 16 = 0 := by
  rw [privateStack, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64)]
  change (sp.toNat + 18446744073709551584) % 16 = 0
  omega

theorem aligned_stack_lane {sp : Address} (aligned : sp.toNat % 16 = 0)
    (offset : Nat) (multiple : offset % 8 = 0) :
    (privateStack sp + BitVec.ofNat 64 offset).toNat % 8 = 0 := by
  have inherited := stack_alignment aligned
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), BitVec.toNat_ofNat]
  rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), multiple, Nat.add_zero, Nat.mod_mod]
  omega

theorem stack_word {sp : Address} (valid : (stackRegion sp).Valid) {offset : Nat}
    (within : offset + 8 ≤ 32) :
    Span (stackRegion sp) (privateStack sp + BitVec.ofNat 64 offset) 8 :=
  inside_region valid within

theorem stackPatch_preserves {p : Placement} {s t : Machine} {base sp addr : Address}
    {inputs : List Region} {out : Region}
    (boundary : Boundary p s base inputs (stackRegion sp) out)
    (loan : Span (stackRegion sp) addr 8) (value query : Address)
    (separate : ∀ a, (stackRegion sp).Contains a → p.physical a ≠ p.physical query) :
    (p.view (VarintPut.RISCV64.patchWord t (p.physical addr) value)).byteAt query =
      (p.view t).byteAt query :=
  VarintPut.RISCV64.patchWord_view_outside p t (p.physical addr) value query (fun i hi => by
    rw [← boundary.contiguous addr (.inl loan) i hi]
    exact separate _ (loan i hi))

theorem Entry.ready {p : Placement} {s t : Machine} {base input out sp target : Address}
    (e : Entry p s base input out sp target) (stable : Stable p s t)
    (loaded : ImageMapped (p.view t) base) (i : Fin 13)
    (pc : t.regs.get? .PC = some (sitePC base i)) : FetchContext (p.view t) t base i :=
  e.boundary.fetchContext stable e.codeValid loaded e.wrapperAligned i pc

def advanceReg (base : Address) (i : Fin 13) (s : Machine)
    (reg : Register) (v : RegisterType reg) : Machine :=
  put (put (prepare base i s) reg v) .PC (sequential base i)

def saveWord (p : Placement) (base : Address) (i : Fin 13) (s : Machine)
    (addr value : Address) : Machine :=
  put (VarintPut.RISCV64.patchWord (prepare base i s) (p.physical addr) value)
    .PC (sequential base i)

theorem advanceReg_pc (base : Address) (i : Fin 13) (s : Machine)
    (reg : Register) (value : RegisterType reg) :
    (advanceReg base i s reg value).regs.get? .PC = some (sequential base i) :=
  read_put _ _ _

theorem advanceReg_value (base : Address) (i : Fin 13) (s : Machine)
    (reg : Register) (value : RegisterType reg) (notPC : reg ≠ .PC) :
    (advanceReg base i s reg value).regs.get? reg = some value := by
  rw [advanceReg, read_put_other _ _ _ _ notPC]
  exact read_put _ _ _

theorem advanceReg_keep (base : Address) (i : Fin 13) (s : Machine)
    (reg q : Register) (value : RegisterType reg)
    (notPC : q ≠ .PC) (notNext : q ≠ .nextPC) (unmodified : q ≠ reg) :
    (advanceReg base i s reg value).regs.get? q = s.regs.get? q := by
  rw [advanceReg, read_put_other _ _ _ _ notPC, read_put_other _ _ _ _ unmodified,
    prepare, read_put_other _ _ _ _ notNext]

theorem saveWord_keep (p : Placement) (base : Address) (i : Fin 13) (s : Machine)
    (addr value : Address) (reg : Register) (notPC : reg ≠ .PC) (notNext : reg ≠ .nextPC) :
    (saveWord p base i s addr value).regs.get? reg = s.regs.get? reg := by
  rw [saveWord, read_put_other _ _ _ _ notPC, VarintPut.RISCV64.patchWord_regs, prepare,
    read_put_other _ _ _ _ notNext]

theorem saveWord_view {p : Placement} {s t : Machine} {base sp addr : Address}
    {inputs : List Region} {out : Region} (boundary : Boundary p s base inputs (stackRegion sp) out)
    (i : Fin 13) (loan : Span (stackRegion sp) addr 8) (value query : Address)
    (separate : ∀ a, (stackRegion sp).Contains a → p.physical a ≠ p.physical query) :
    (p.view (saveWord p base i t addr value)).byteAt query = (p.view t).byteAt query :=
  stackPatch_preserves (t := t) boundary loan value query separate

private theorem wrapper_extent : image.length ≤ executableExtent := by decide +kernel
private theorem writer_extent : VarintPut.RISCV64.imageBytes.length ≤ VarintPut.RISCV64.executableExtent :=
  by decide +kernel

theorem Entry.storeImage {p : Placement} {s t : Machine} {base input out sp target addr : Address}
    (e : Entry p s base input out sp target) (i : Fin 13) (loan : Span (stackRegion sp) addr 8)
    (value : Address) (loaded : ImageMapped (p.view t) base) :
    ImageMapped (p.view (saveWord p base i t addr value)) base := by
  intro j hj
  rw [saveWord_view e.boundary i loan value (base + BitVec.ofNat 64 j) (fun a inside =>
    e.stackCode a inside _ (region_contains_offset _ e.codeValid _ (by change j < executableExtent; have := wrapper_extent; omega)))]
  exact loaded j hj

theorem Entry.storeWriterImage {p : Placement} {s t : Machine} {base input out sp target addr : Address}
    (e : Entry p s base input out sp target) (i : Fin 13) (loan : Span (stackRegion sp) addr 8)
    (value : Address) (loaded : VarintPut.RISCV64.ImageMapped (p.view t) (writer base)) :
    VarintPut.RISCV64.ImageMapped (p.view (saveWord p base i t addr value)) (writer base) := by
  intro j hj
  rw [saveWord_view e.boundary i loan value (writer base + BitVec.ofNat 64 j) (fun a inside =>
    e.stackWriter a inside _ (region_contains_offset _ e.writerValid _ (by change j < VarintPut.RISCV64.executableExtent; have := writer_extent; omega)))]
  exact loaded j hj

theorem Entry.storeWord {p : Placement} {s t : Machine} {base input out sp target : Address}
    (e : Entry p s base input out sp target) (i : Fin 13) {offset : Nat}
    (within : offset + 8 ≤ 32) (value : Address) :
    mappedBytes (p.view (saveWord p base i t (privateStack sp + BitVec.ofNat 64 offset) value))
      (privateStack sp + BitVec.ofNat 64 offset) 8 = value :=
  mapped_saved_word p t _ value (e.boundary.contiguous _ (.inl (stack_word e.stackValid within)))

theorem Entry.storeOtherWord {p : Placement} {s t : Machine} {base input out sp target : Address}
    (e : Entry p s base input out sp target) (i : Fin 13) {offset other : Nat}
    (within : offset + 8 ≤ 32) (otherWithin : other + 8 ≤ 32)
    (disjoint : offset + 8 ≤ other ∨ other + 8 ≤ offset) (value : Address) :
    mappedBytes (p.view (saveWord p base i t (privateStack sp + BitVec.ofNat 64 offset) value))
      (privateStack sp + BitVec.ofNat 64 other) 8 =
      mappedBytes (p.view t) (privateStack sp + BitVec.ofNat 64 other) 8 := by
  apply mapped_outside_word
  intro k hk j hj clash
  let a := privateStack sp + BitVec.ofNat 64 offset
  let b := privateStack sp + BitVec.ofNat 64 other
  have loanA : Span (stackRegion sp) a 8 := stack_word e.stackValid within
  have loanB : Span (stackRegion sp) b 8 := stack_word e.stackValid otherWithin
  rw [← e.boundary.contiguous a (.inl loanA) j hj] at clash
  have equal := e.stackUnique _ _ (loanB k hk) (loanA j hj) clash
  change privateStack sp + BitVec.ofNat 64 other + BitVec.ofNat 64 k =
    privateStack sp + BitVec.ofNat 64 offset + BitVec.ofNat 64 j at equal
  rw [address_offset, address_offset] at equal
  have cancelled := congrArg (fun x => x - privateStack sp) equal
  simp only [BitVec.add_comm (privateStack sp), BitVec.add_sub_cancel] at cancelled
  have n := congrArg BitVec.toNat cancelled
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : other + k < 2^64),
    Nat.mod_eq_of_lt (by omega : offset + j < 2^64)] at n
  omega

def branchToWriter (base : Address) (i : Fin 13) (s : Machine) : Machine :=
  put (put (put (prepare base i s) .nextPC (writer base)) .x1 (sequential base i)) .PC (writer base)

theorem branchToWriter_keep (base : Address) (i : Fin 13) (s : Machine) (reg : Register)
    (notPC : reg ≠ .PC) (notNext : reg ≠ .nextPC) (notLink : reg ≠ .x1) :
    (branchToWriter base i s).regs.get? reg = s.regs.get? reg := by
  rw [branchToWriter, read_put_other _ _ _ _ notPC, read_put_other _ _ _ _ notLink,
    read_put_other _ _ _ _ notNext, prepare, read_put_other _ _ _ _ notNext]

theorem branchToWriter_pc (base : Address) (i : Fin 13) (s : Machine) :
    (branchToWriter base i s).regs.get? .PC = some (writer base) := read_put _ _ _

theorem branchToWriter_link (base : Address) (i : Fin 13) (s : Machine) :
    (branchToWriter base i s).regs.get? .x1 = some (sequential base i) := by
  rw [branchToWriter, read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem Stable.branchWithLink {p : Placement} {s t : Machine} (stable : Stable p s t)
    (base : Address) (i : Fin 13) : Stable p s (branchToWriter base i t) :=
  ((((stable.prepare base i).put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl)

theorem next_site (base : Address) (index : Fin 12) :
    sequential base ⟨index.val, by omega⟩ = sitePC base ⟨index.val + 1, by omega⟩ := by
  have steps : (siteAt ⟨index.val, by omega⟩).offset +
      (siteAt ⟨index.val, by omega⟩).encoding.width = (siteAt ⟨index.val + 1, by omega⟩).offset :=
    (show ∀ i : Fin 12, (siteAt ⟨i.val, by omega⟩).offset +
      (siteAt ⟨i.val, by omega⟩).encoding.width = (siteAt ⟨i.val + 1, by omega⟩).offset
      by decide +kernel) index
  unfold sequential sitePC
  rw [address_offset, steps]

structure CallStage (p : Placement) (s t : Machine) (base input out sp : Address) : Prop where
  stable : Stable p s t
  image : ImageMapped (p.view t) base
  writerImage : VarintPut.RISCV64.ImageMapped (p.view t) (writer base)
  stack : t.regs.get? .x2 = some (privateStack sp)
  inputPtr : t.regs.get? .x10 = some input
  outputPtr : t.regs.get? .x11 = some out

theorem CallStage.store {p : Placement} {s t : Machine} {base input out sp link addr : Address}
    (e : Entry p s base input out sp link) (prior : CallStage p s t base input out sp)
    (i : Fin 13) (pc : t.regs.get? .PC = some (sitePC base i))
    (src : regidx) (imm : BitVec 12) (value : Address)
    (instruction : (siteAt i).scalar = .STORE (imm, src, .Regidx 2, 8))
    (known : (rX_bits src).run (prepare base i t) = .ok value (prepare base i t))
    (loan : Span (stackRegion sp) addr 8) (aligned : addr.toNat % 8 = 0)
    (effective : privateStack sp + imm.signExtend 64 = addr) :
    fetchedStep base i t (saveWord p base i t addr value) ∧
      CallStage p s (saveWord p base i t addr value) base input out sp := by
  have ready := e.ready prior.stable prior.image i pc
  obtain ⟨retired, stable⟩ := e.boundary.stackStore prior.stable ready src imm value instruction
    known prior.stack aligned loan effective
  refine ⟨retired, stable, e.storeImage i loan value prior.image,
    e.storeWriterImage i loan value prior.writerImage, ?_, ?_, ?_⟩
  · exact (saveWord_keep p base i t addr value .x2 (by decide) (by decide)).trans prior.stack
  · exact (saveWord_keep p base i t addr value .x10 (by decide) (by decide)).trans prior.inputPtr
  · exact (saveWord_keep p base i t addr value .x11 (by decide) (by decide)).trans prior.outputPtr

theorem initial_stage {p : Placement} {s : Machine} {base input out sp link : Address}
    (e : Entry p s base input out sp link) :
    let a := advanceReg base 0 s .x2 (privateStack sp)
    fetchedStep base 0 s a ∧ CallStage p s a base input out sp ∧ a.regs.get? .x1 = some link := by
  let a := advanceReg base 0 s .x2 (privateStack sp)
  have stable := Stable.refl p s
  refine ⟨stack_enter (e.ready stable e.loaded 0 e.pc) e.stackPtr, ?_, ?_⟩
  · refine ⟨(((stable.prepare base 0).put .x2 _ rfl).put .PC _ rfl), e.loaded, e.writerLoaded,
      advanceReg_value base 0 s .x2 _ (by decide), ?_, ?_⟩
    · exact (advanceReg_keep base 0 s .x2 .x10 _ (by decide) (by decide) (by decide)).trans e.inputPtr
    · exact (advanceReg_keep base 0 s .x2 .x11 _ (by decide) (by decide) (by decide)).trans e.outputPtr
  · exact (advanceReg_keep base 0 s .x2 .x1 _ (by decide) (by decide) (by decide)).trans e.link

private theorem CallStage.enterFirstWriter {p : Placement} {s t : Machine} {base input out sp link : Address}
    (e : Entry p s base input out sp link) (prior : CallStage p s t base input out sp)
    (pc : t.regs.get? .PC = some (sitePC base 4)) :
    let call := branchToWriter base 4 t
    fetchedStep base 4 t call ∧ Stable p s call ∧ ImageMapped (p.view call) base ∧
      call.regs.get? .x2 = some (privateStack sp) ∧
      VarintPut.RISCV64.Entry p call (writer base) input out (sequential base 4)
        [inputRegion input] (outputRegion out) := by
  let call := branchToWriter base 4 t
  have stableCall := prior.stable.branchWithLink base 4
  have t4 := call_first_writer (e.ready prior.stable prior.image 4 pc)
    (e.boundary.profile _ (prior.stable.prepare base 4)).compressed e.writerTarget
  have inLoan : Span (inputRegion input) input 8 := by
    simpa only [inputRegion, BitVec.add_zero] using inside_region e.inputValid (offset := 0) (width := 8)
      (by change 0 + 8 ≤ 16; decide)
  have outLoan : Span (outputRegion out) out 24 := by
    simpa only [outputRegion, BitVec.add_zero] using inside_region e.outputValid (offset := 0) (width := 24)
      (by change 0 + 24 ≤ 48; decide)
  have inExtent : input.toNat + 8 ≤ 2^64 := by
    have h := e.inputValid
    change input.toNat + 16 ≤ 2^64 at h
    omega
  have outExtent : out.toNat + 8 ≤ 2^64 := by
    have h := e.outputValid
    change out.toNat + 48 ≤ 2^64 at h
    omega
  have atIn : call.regs.get? .x10 = some input :=
    (branchToWriter_keep base 4 t .x10 (by decide) (by decide) (by decide)).trans prior.inputPtr
  have atOut : call.regs.get? .x11 = some out :=
    (branchToWriter_keep base 4 t .x11 (by decide) (by decide) (by decide)).trans prior.outputPtr
  have atSP : call.regs.get? .x2 = some (privateStack sp) :=
    (branchToWriter_keep base 4 t .x2 (by decide) (by decide) (by decide)).trans prior.stack
  have wr := e.boundary.writerEntry stableCall e.writerValid prior.writerImage e.writerAligned
    (branchToWriter_pc base 4 t) atIn atOut (branchToWriter_link base 4 t) atSP
    e.inputAligned e.outputAligned (stack_alignment e.stackAligned) inExtent outExtent e.firstContinuation
    ⟨inputRegion input, by simp, inLoan⟩ outLoan
    (fun i hi j hj => e.inputOutput _ (inLoan i hi) _ (outLoan j hj)) e.firstOutside
  exact ⟨t4, stableCall, prior.image, atSP, wr⟩

structure Saved (p : Placement) (s : Machine) (input out sp link : Address) : Prop where
  inputWord : mappedBytes (p.view s) (privateStack sp) 8 = input
  outputWord : mappedBytes (p.view s) (privateStack sp + 8#64) 8 = out
  linkWord : mappedBytes (p.view s) (privateStack sp + 24#64) 8 = link

private theorem saved_preamble {p : Placement} {s t : Machine} {base input out sp link : Address}
    (e : Entry p s base input out sp link) :
    let b := saveWord p base 1 t (privateStack sp + 24#64) link
    let c := saveWord p base 2 b (privateStack sp) input
    let d := saveWord p base 3 c (privateStack sp + 8#64) out
    Saved p (branchToWriter base 4 d) input out sp link := by
  let b := saveWord p base 1 t (privateStack sp + 24#64) link
  let c := saveWord p base 2 b (privateStack sp) input
  let d := saveWord p base 3 c (privateStack sp + 8#64) out
  have bLink : mappedBytes (p.view b) (privateStack sp + 24#64) 8 = link :=
    e.storeWord 1 (offset := 24) (by decide) link
  have cInput : mappedBytes (p.view c) (privateStack sp) 8 = input := by
    simpa only [BitVec.add_zero] using e.storeWord (t := b) 2 (offset := 0) (by decide) input
  have cLink : mappedBytes (p.view c) (privateStack sp + 24#64) 8 = link := by
    exact ((by simpa only [BitVec.add_zero] using
      e.storeOtherWord (t := b) 2 (offset := 0) (other := 24) (by decide) (by decide) (by decide) input :
      mappedBytes (p.view c) (privateStack sp + 24#64) 8 = mappedBytes (p.view b) (privateStack sp + 24#64) 8)).trans bLink
  refine ⟨?_, e.storeWord 3 (offset := 8) (by decide) out, ?_⟩
  · have keep : mappedBytes (p.view d) (privateStack sp) 8 = mappedBytes (p.view c) (privateStack sp) 8 := by
      simpa only [BitVec.add_zero] using e.storeOtherWord (t := c) 3
        (offset := 8) (other := 0) (by decide) (by decide) (by decide) out
    exact keep.trans cInput
  · exact (e.storeOtherWord (t := c) 3 (offset := 8) (other := 24)
      (by decide) (by decide) (by decide) out).trans cLink

def Outside (p : Placement) (s t : Machine) (loans : List Region) : Prop :=
  ∀ a, (∀ r ∈ loans, ¬VarintPut.RISCV64.OutputBacking p r a) →
    t.mem[a.toNat]? = s.mem[a.toNat]?

theorem Outside.same {p : Placement} {s t : Machine} {loans : List Region} (mem : t.mem = s.mem) :
    Outside p s t loans := by
  intro a _
  rw [mem]

theorem Outside.trans {p : Placement} {s t u : Machine} {loans : List Region}
    (first : Outside p s t loans) (second : Outside p t u loans) : Outside p s u loans :=
  fun a h => (second a h).trans (first a h)

theorem Outside.ofWriter {p : Placement} {s t : Machine} {loans : List Region} {output : Region}
    (frame : VarintPut.RISCV64.Frame p output s t) (member : output ∈ loans) : Outside p s t loans :=
  fun a away => frame.outside a (away output member)

theorem Outside.savedWord {p : Placement} {s t : Machine} {base sp addr : Address}
    {inputs : List Region} {out : Region} {loans : List Region}
    (b : Boundary p s base inputs (stackRegion sp) out) (loan : Span (stackRegion sp) addr 8)
    (member : stackRegion sp ∈ loans) (i : Fin 13) (word : Address) :
    Outside p t (saveWord p base i t addr word) loans := by
  have patches := (VarintPut.RISCV64.Frame.refl p (stackRegion sp) (prepare base i t)).patchWord
    addr word loan (b.contiguous addr (.inl loan)) (fun j hj => b.ordinary _ (.inl (loan j hj)))
  exact fun a avoid => patches.outside a (avoid _ member)

theorem Outside.word_agree {p : Placement} {s t : Machine} {loans : List Region} {addr : Address}
    (frame : Outside p s t loans)
    (apart : ∀ i < 8, ∀ r ∈ loans, ¬VarintPut.RISCV64.OutputBacking p r
      (p.physical (addr + BitVec.ofNat 64 i))) :
    mappedBytes (p.view t) addr 8 = mappedBytes (p.view s) addr 8 := by
  apply mapped_equal
  intro i hi
  change (t.mem[(p.physical (addr + BitVec.ofNat 64 i)).toNat]?).getD 0 =
    (s.mem[(p.physical (addr + BitVec.ofNat 64 i)).toNat]?).getD 0
  rw [frame _ (apart i hi)]

private theorem preamble_frame {p : Placement} {s t : Machine} {base input out sp link : Address}
    (e : Entry p s base input out sp link) :
    let b := saveWord p base 1 t (privateStack sp + 24#64) link
    let c := saveWord p base 2 b (privateStack sp) input
    let d := saveWord p base 3 c (privateStack sp + 8#64) out
    Outside p t (branchToWriter base 4 d) [stackRegion sp] := by
  let b := saveWord p base 1 t (privateStack sp + 24#64) link
  let c := saveWord p base 2 b (privateStack sp) input
  let d := saveWord p base 3 c (privateStack sp + 8#64) out
  have l1 : Span (stackRegion sp) (privateStack sp + 24#64) 8 := stack_word e.stackValid (offset := 24) (by decide)
  have l2 : Span (stackRegion sp) (privateStack sp) 8 := by
    simpa only [BitVec.add_zero] using stack_word e.stackValid (offset := 0) (by decide)
  have l3 : Span (stackRegion sp) (privateStack sp + 8#64) 8 := stack_word e.stackValid (offset := 8) (by decide)
  have member : stackRegion sp ∈ [stackRegion sp] := List.mem_cons_self
  have f1 : Outside p t b [stackRegion sp] := Outside.savedWord e.boundary l1 member 1 link
  have f2 : Outside p b c [stackRegion sp] := Outside.savedWord e.boundary l2 member 2 input
  have f3 : Outside p c d [stackRegion sp] := Outside.savedWord e.boundary l3 member 3 out
  exact f1.trans (f2.trans (f3.trans (Outside.same rfl)))

theorem prologue {p : Placement} {s : Machine} {base input out sp link : Address}
    (e : Entry p s base input out sp link) :
    ∃ a b c d call, fetchedStep base 0 s a ∧ fetchedStep base 1 a b ∧ fetchedStep base 2 b c ∧
      fetchedStep base 3 c d ∧ fetchedStep base 4 d call ∧
      Stable p s call ∧ ImageMapped (p.view call) base ∧ Saved p call input out sp link ∧
      call.regs.get? .x2 = some (privateStack sp) ∧ Outside p s call [stackRegion sp] ∧
      VarintPut.RISCV64.Entry p call (writer base) input out (sequential base 4)
        [inputRegion input] (outputRegion out) := by
  let a := advanceReg base 0 s .x2 (privateStack sp)
  let b := saveWord p base 1 a (privateStack sp + 24#64) link
  let c := saveWord p base 2 b (privateStack sp) input
  let d := saveWord p base 3 c (privateStack sp + 8#64) out
  let call := branchToWriter base 4 d
  obtain ⟨t0, sa, aLink⟩ := initial_stage e
  have pa : a.regs.get? .PC = some (sitePC base 1) :=
    (advanceReg_pc base 0 s .x2 _).trans (congrArg some (next_site base 0))
  have savedLink : (prepare base 1 a).regs.get? .x1 = some link :=
    (read_put_other _ _ _ _ (by decide)).trans aLink
  have l1 : Span (stackRegion sp) (privateStack sp + 24#64) 8 := stack_word e.stackValid (offset := 24) (by decide)
  have l2 : Span (stackRegion sp) (privateStack sp) 8 := by
    simpa only [BitVec.add_zero] using stack_word e.stackValid (offset := 0) (by decide)
  have l3 : Span (stackRegion sp) (privateStack sp + 8#64) 8 := stack_word e.stackValid (offset := 8) (by decide)
  have al0 : (privateStack sp).toNat % 8 = 0 := by
    simpa only [BitVec.add_zero] using aligned_stack_lane e.stackAligned 0 (by decide)
  obtain ⟨t1, sb⟩ := CallStage.store e sa 1 pa (.Regidx 1) 24 link rfl (read_link _ _ savedLink) l1
    (aligned_stack_lane e.stackAligned 24 (by decide)) rfl
  have pb : b.regs.get? .PC = some (sitePC base 2) :=
    (read_put _ _ _).trans (congrArg some (next_site base 1))
  have savedIn : (prepare base 2 b).regs.get? .x10 = some input :=
    (read_put_other _ _ _ _ (by decide)).trans sb.inputPtr
  obtain ⟨t2, sc⟩ := CallStage.store e sb 2 pb (.Regidx 10) 0 input rfl
    (read_input _ _ savedIn) l2 al0 (BitVec.add_zero _)
  have pc : c.regs.get? .PC = some (sitePC base 3) :=
    (read_put _ _ _).trans (congrArg some (next_site base 2))
  have savedOut : (prepare base 3 c).regs.get? .x11 = some out :=
    (read_put_other _ _ _ _ (by decide)).trans sc.outputPtr
  obtain ⟨t3, sd⟩ := CallStage.store e sc 3 pc (.Regidx 11) 8 out rfl
    (read_output _ _ savedOut) l3 (aligned_stack_lane e.stackAligned 8 (by decide)) rfl
  have pd : d.regs.get? .PC = some (sitePC base 4) :=
    (read_put _ _ _).trans (congrArg some (next_site base 3))
  obtain ⟨t4, stableCall, dImage, atSP, wr⟩ := CallStage.enterFirstWriter e sd pd
  exact ⟨a, b, c, d, call, t0, t1, t2, t3, t4, stableCall, dImage, saved_preamble (t := a) e, atSP,
    (Outside.same rfl).trans (preamble_frame (t := a) e), wr⟩

theorem Saved.afterWriter {p : Placement} {call returned : Machine}
    {input out sp link : Address} (saved : Saved p call input out sp link)
    (separate : physicalApart p (stackRegion sp) (outputRegion out))
    (valid : (stackRegion sp).Valid)
    (frame : VarintPut.RISCV64.Frame p (outputRegion out) call returned) :
    Saved p returned input out sp link := by
  have preserved (offset : Nat) (within : offset + 8 ≤ 32) :
      mappedBytes (p.view returned) (privateStack sp + BitVec.ofNat 64 offset) 8 =
      mappedBytes (p.view call) (privateStack sp + BitVec.ofNat 64 offset) 8 := by
    apply mapped_equal
    intro i hi
    apply frame.view_outside
    intro a belongs clash
    exact separate _ (stack_word valid within i hi) a belongs clash.symm
  have start : mappedBytes (p.view returned) (privateStack sp) 8 = mappedBytes (p.view call) (privateStack sp) 8 := by
    simpa only [BitVec.add_zero] using preserved 0 (by decide)
  exact ⟨start.trans saved.inputWord, (preserved 8 (by decide)).trans saved.outputWord,
    (preserved 24 (by decide)).trans saved.linkWord⟩

theorem Entry.wrapper_afterWriter {p : Placement} {s call returned : Machine}
    {base input out sp link : Address} (e : Entry p s base input out sp link)
    (loaded : ImageMapped (p.view call) base)
    (frame : VarintPut.RISCV64.Frame p (outputRegion out) call returned) :
    ImageMapped (p.view returned) base := by
  intro i hi
  rw [frame.view_outside]
  · exact loaded i hi
  · intro a inside
    exact e.outputCode a inside _ (region_contains_offset _ e.codeValid i
      (by change i < executableExtent; have := wrapper_extent; omega))

private theorem write_x10 (s : Machine) (v : BitVec 64) :
    (wX_bits (.Regidx 10) v).run s = .ok () (put s .x10 v) := rfl

private theorem write_x11 (s : Machine) (v : BitVec 64) :
    (wX_bits (.Regidx 11) v).run s = .ok () (put s .x11 v) := rfl

private theorem write_x1 (s : Machine) (v : BitVec 64) :
    (wX_bits (.Regidx 1) v).run s = .ok () (put s .x1 v) := rfl

private theorem aligned_advance (a : Address) (n : Nat) (aligned : a.toNat % 8 = 0)
    (multiple : n % 8 = 0) : (a + BitVec.ofNat 64 n).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), BitVec.toNat_ofNat, Nat.add_mod,
    Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), aligned, multiple, Nat.zero_add]

private theorem extent_advance (a : Address) (n width : Nat) (bound : a.toNat + n + width ≤ 2^64)
    (positive : width > 0) : (a + BitVec.ofNat 64 n).toNat + width ≤ 2^64 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2^64),
    Nat.mod_eq_of_lt (by omega : a.toNat + n < 2^64)]
  exact bound

private theorem reload_input {p : Placement} {s t : Machine} {base input out sp link : Address}
    (e : Entry p s base input out sp link) (stable : Stable p s t) (saved : Saved p t input out sp link)
    (spAt : t.regs.get? .x2 = some (privateStack sp))
    (loaded : ImageMapped (p.view t) base) (pc : t.regs.get? .PC = some (sitePC base 5)) :
    fetchedStep base 5 t (advanceReg base 5 t .x10 input) ∧
      Stable p s (advanceReg base 5 t .x10 input) := by
  have loan : Span (stackRegion sp) (privateStack sp) 8 := by
    simpa only [BitVec.add_zero] using stack_word e.stackValid (offset := 0) (by decide)
  have aligned : (privateStack sp).toNat % 8 = 0 := by
    simpa only [BitVec.add_zero] using aligned_stack_lane e.stackAligned 0 (by decide)
  have h := e.boundary.stackLoad stable (e.ready stable loaded 5 pc) (.Regidx 10) .x10 id 0 rfl rfl
    (by decide) (write_x10 _) spAt aligned loan (BitVec.add_zero _)
  change fetchedStep base 5 t (advanceReg base 5 t .x10 (mappedBytes (p.view t) (privateStack sp) 8)) ∧
    Stable p s (advanceReg base 5 t .x10 (mappedBytes (p.view t) (privateStack sp) 8)) at h
  rw [saved.inputWord] at h
  exact h

private theorem reload_output {p : Placement} {s t : Machine} {base input out sp link : Address}
    (e : Entry p s base input out sp link) (stable : Stable p s t) (saved : Saved p t input out sp link)
    (spAt : t.regs.get? .x2 = some (privateStack sp))
    (loaded : ImageMapped (p.view t) base) (pc : t.regs.get? .PC = some (sitePC base 6)) :
    fetchedStep base 6 t (advanceReg base 6 t .x11 out) ∧
      Stable p s (advanceReg base 6 t .x11 out) := by
  have loan : Span (stackRegion sp) (privateStack sp + 8#64) 8 :=
    stack_word e.stackValid (offset := 8) (by decide)
  have h := e.boundary.stackLoad stable (e.ready stable loaded 6 pc) (.Regidx 11) .x11 id 8 rfl rfl
    (by decide) (write_x11 _) spAt (aligned_stack_lane e.stackAligned 8 (by decide)) loan rfl
  change fetchedStep base 6 t (advanceReg base 6 t .x11 (mappedBytes (p.view t) (privateStack sp + 8#64) 8)) ∧
    Stable p s (advanceReg base 6 t .x11 (mappedBytes (p.view t) (privateStack sp + 8#64) 8)) at h
  rw [saved.outputWord] at h
  exact h

private theorem enterSecondWriter {p : Placement} {s t : Machine} {base input out sp link : Address}
    (e : Entry p s base input out sp link) (stable : Stable p s t)
    (image : ImageMapped (p.view t) base)
    (writerImage : VarintPut.RISCV64.ImageMapped (p.view t) (writer base))
    (pc : t.regs.get? .PC = some (sitePC base 9))
    (inAt : t.regs.get? .x10 = some (input + 8#64)) (outAt : t.regs.get? .x11 = some (out + 24#64))
    (spAt : t.regs.get? .x2 = some (privateStack sp)) :
    let call := branchToWriter base 9 t
    fetchedStep base 9 t call ∧ Stable p s call ∧
      call.regs.get? .x2 = some (privateStack sp) ∧
      VarintPut.RISCV64.Entry p call (writer base) (input + 8#64) (out + 24#64) (sequential base 9)
        [inputRegion input] (outputRegion out) := by
  let call := branchToWriter base 9 t
  have stableCall := stable.branchWithLink base 9
  have t9 := call_second_writer (e.ready stable image 9 pc)
    (e.boundary.profile _ (stable.prepare base 9)).compressed e.writerTarget
  have inLoan : Span (inputRegion input) (input + 8#64) 8 :=
    inside_region e.inputValid (offset := 8) (width := 8) (by change 8 + 8 ≤ 16; decide)
  have outLoan : Span (outputRegion out) (out + 24#64) 24 :=
    inside_region e.outputValid (offset := 24) (width := 24) (by change 24 + 24 ≤ 48; decide)
  have inExtent : (input + 8#64).toNat + 8 ≤ 2^64 :=
    extent_advance input 8 8 (by exact e.inputValid) (by decide)
  have outExtent : (out + 24#64).toNat + 8 ≤ 2^64 :=
    extent_advance out 24 8 (by have h := e.outputValid; change out.toNat + 48 ≤ 2^64 at h; omega) (by decide)
  have atIn : call.regs.get? .x10 = some (input + 8#64) :=
    (branchToWriter_keep base 9 t .x10 (by decide) (by decide) (by decide)).trans inAt
  have atOut : call.regs.get? .x11 = some (out + 24#64) :=
    (branchToWriter_keep base 9 t .x11 (by decide) (by decide) (by decide)).trans outAt
  have atSP : call.regs.get? .x2 = some (privateStack sp) :=
    (branchToWriter_keep base 9 t .x2 (by decide) (by decide) (by decide)).trans spAt
  have wr := e.boundary.writerEntry stableCall e.writerValid writerImage e.writerAligned
    (branchToWriter_pc base 9 t) atIn atOut (branchToWriter_link base 9 t) atSP
    (aligned_advance input 8 e.inputAligned (by decide)) (aligned_advance out 24 e.outputAligned (by decide))
    (stack_alignment e.stackAligned) inExtent outExtent e.secondContinuation
    ⟨inputRegion input, by simp, inLoan⟩ outLoan
    (fun i hi j hj => e.inputOutput _ (inLoan i hi) _ (outLoan j hj)) e.secondOutside
  exact ⟨t9, stableCall, atSP, wr⟩

theorem second_setup {p : Placement} {s f : Machine} {base input out sp link : Address}
    (e : Entry p s base input out sp link) (stable : Stable p s f) (saved : Saved p f input out sp link)
    (image : ImageMapped (p.view f) base)
    (writerImage : VarintPut.RISCV64.ImageMapped (p.view f) (writer base))
    (pc : f.regs.get? .PC = some (sequential base 4))
    (spAt : f.regs.get? .x2 = some (privateStack sp)) :
    ∃ a b c d call, fetchedStep base 5 f a ∧ fetchedStep base 6 a b ∧ fetchedStep base 7 b c ∧
      fetchedStep base 8 c d ∧ fetchedStep base 9 d call ∧
      Stable p s call ∧ call.mem = f.mem ∧ call.regs.get? .x2 = some (privateStack sp) ∧
      VarintPut.RISCV64.Entry p call (writer base) (input + 8#64) (out + 24#64) (sequential base 9)
        [inputRegion input] (outputRegion out) := by
  let a := advanceReg base 5 f .x10 input
  let b := advanceReg base 6 a .x11 out
  let c := advanceReg base 7 b .x10 (input + 8#64)
  let d := advanceReg base 8 c .x11 (out + 24#64)
  let call := branchToWriter base 9 d
  obtain ⟨t5, sa⟩ := reload_input e stable saved spAt image (pc.trans (congrArg some (next_site base 4)))
  have pa : a.regs.get? .PC = some (sitePC base 6) :=
    (advanceReg_pc base 5 f .x10 input).trans (congrArg some (next_site base 5))
  have asp : a.regs.get? .x2 = some (privateStack sp) :=
    (advanceReg_keep base 5 f .x10 .x2 input (by decide) (by decide) (by decide)).trans spAt
  have aSaved : Saved p a input out sp link := ⟨saved.inputWord, saved.outputWord, saved.linkWord⟩
  obtain ⟨t6, sb⟩ := reload_output e sa aSaved asp image pa
  have pb : b.regs.get? .PC = some (sitePC base 7) :=
    (advanceReg_pc base 6 a .x11 out).trans (congrArg some (next_site base 6))
  have bx10 : b.regs.get? .x10 = some input :=
    (advanceReg_keep base 6 a .x11 .x10 out (by decide) (by decide) (by decide)).trans
      (advanceReg_value base 5 f .x10 input (by decide))
  have t7 := shift_input (e.ready sb image 7 pb) bx10
  have sc : Stable p s c := (((sb.prepare base 7).put .x10 _ rfl).put .PC _ rfl)
  have pC : c.regs.get? .PC = some (sitePC base 8) :=
    (advanceReg_pc base 7 b .x10 _).trans (congrArg some (next_site base 7))
  have cx11 : c.regs.get? .x11 = some out :=
    (advanceReg_keep base 7 b .x10 .x11 _ (by decide) (by decide) (by decide)).trans
      (advanceReg_value base 6 a .x11 out (by decide))
  have t8 := shift_output (e.ready sc image 8 pC) cx11
  have sd : Stable p s d := (((sc.prepare base 8).put .x11 _ rfl).put .PC _ rfl)
  have pd : d.regs.get? .PC = some (sitePC base 9) :=
    (advanceReg_pc base 8 c .x11 _).trans (congrArg some (next_site base 8))
  have dx10 : d.regs.get? .x10 = some (input + 8#64) :=
    (advanceReg_keep base 8 c .x11 .x10 _ (by decide) (by decide) (by decide)).trans
      (advanceReg_value base 7 b .x10 _ (by decide))
  have dx11 : d.regs.get? .x11 = some (out + 24#64) := advanceReg_value base 8 c .x11 _ (by decide)
  have dsp : d.regs.get? .x2 = some (privateStack sp) :=
    (advanceReg_keep base 8 c .x11 .x2 _ (by decide) (by decide) (by decide)).trans
      ((advanceReg_keep base 7 b .x10 .x2 _ (by decide) (by decide) (by decide)).trans
        ((advanceReg_keep base 6 a .x11 .x2 _ (by decide) (by decide) (by decide)).trans asp))
  obtain ⟨t9, stableCall, callSP, wr⟩ := enterSecondWriter e sd image writerImage pd dx10 dx11 dsp
  exact ⟨a, b, c, d, call, t5, t6, t7, t8, t9, stableCall, rfl, callSP, wr⟩

private theorem reload_link {p : Placement} {s t : Machine} {base input out sp link : Address}
    (e : Entry p s base input out sp link) (stable : Stable p s t) (saved : Saved p t input out sp link)
    (spAt : t.regs.get? .x2 = some (privateStack sp))
    (image : ImageMapped (p.view t) base) (pc : t.regs.get? .PC = some (sitePC base 10)) :
    fetchedStep base 10 t (advanceReg base 10 t .x1 link) ∧
      Stable p s (advanceReg base 10 t .x1 link) := by
  have loan : Span (stackRegion sp) (privateStack sp + 24#64) 8 :=
    stack_word e.stackValid (offset := 24) (by decide)
  have h := e.boundary.stackLoad stable (e.ready stable image 10 pc) (.Regidx 1) .x1 id 24 rfl rfl
    (by decide) (write_x1 _) spAt (aligned_stack_lane e.stackAligned 24 (by decide)) loan rfl
  change fetchedStep base 10 t (advanceReg base 10 t .x1 (mappedBytes (p.view t) (privateStack sp + 24#64) 8)) ∧
    Stable p s (advanceReg base 10 t .x1 (mappedBytes (p.view t) (privateStack sp + 24#64) 8)) at h
  rw [saved.linkWord] at h
  exact h

theorem epilogue {p : Placement} {s f : Machine} {base input out sp link : Address}
    (e : Entry p s base input out sp link) (stable : Stable p s f) (saved : Saved p f input out sp link)
    (image : ImageMapped (p.view f) base)
    (pc : f.regs.get? .PC = some (sequential base 9))
    (spAt : f.regs.get? .x2 = some (privateStack sp)) (zero : f.regs.get? .x10 = some 0#64) :
    ∃ a b final, fetchedStep base 10 f a ∧ fetchedStep base 11 a b ∧ fetchedStep base 12 b final ∧
      Stable p s final ∧ final.mem = f.mem ∧ final.regs.get? .PC = some link ∧
      final.regs.get? .x1 = some link ∧ final.regs.get? .x2 = some sp ∧ final.regs.get? .x10 = some 0#64 := by
  let a := advanceReg base 10 f .x1 link
  let b := advanceReg base 11 a .x2 (privateStack sp + 32#64)
  let final := put (put (prepare base 12 b) .nextPC link) .PC link
  obtain ⟨t10, sa⟩ := reload_link e stable saved spAt image (pc.trans (congrArg some (next_site base 9)))
  have pa : a.regs.get? .PC = some (sitePC base 11) :=
    (advanceReg_pc base 10 f .x1 link).trans (congrArg some (next_site base 10))
  have asp : a.regs.get? .x2 = some (privateStack sp) :=
    (advanceReg_keep base 10 f .x1 .x2 link (by decide) (by decide) (by decide)).trans spAt
  have t11 := stack_leave (e.ready sa image 11 pa) asp
  have sb : Stable p s b := (((sa.prepare base 11).put .x2 _ rfl).put .PC _ rfl)
  have pb : b.regs.get? .PC = some (sitePC base 12) :=
    (advanceReg_pc base 11 a .x2 _).trans (congrArg some (next_site base 11))
  have blr : b.regs.get? .x1 = some link :=
    (advanceReg_keep base 11 a .x2 .x1 _ (by decide) (by decide) (by decide)).trans
      (advanceReg_value base 10 f .x1 link (by decide))
  have profile := e.boundary.profile _ (sb.prepare base 12)
  have t12 := return_to_caller (e.ready sb image 12 pb) blr e.targetAligned profile.compressed profile.noLandingPads
  have done : Stable p s final := (((sb.prepare base 12).put .nextPC _ rfl).put .PC _ rfl)
  have preserved (r : Register) (npc : r ≠ .PC) (nnext : r ≠ .nextPC) :
      final.regs.get? r = b.regs.get? r := by
    show (put (put (prepare base 12 b) .nextPC link) .PC link).regs.get? r = _
    rw [read_put_other _ _ _ _ npc, read_put_other _ _ _ _ nnext, prepare, read_put_other _ _ _ _ nnext]
  have stackFinal : final.regs.get? .x2 = some sp := by
    rw [preserved .x2 (by decide) (by decide), advanceReg_value base 11 a .x2 _ (by decide)]
    simp [privateStack, BitVec.add_assoc]
  have zeroFinal : final.regs.get? .x10 = some 0#64 :=
    (preserved .x10 (by decide) (by decide)).trans
      ((advanceReg_keep base 11 a .x2 .x10 _ (by decide) (by decide) (by decide)).trans
        ((advanceReg_keep base 10 f .x1 .x10 link (by decide) (by decide) (by decide)).trans zero))
  exact ⟨a, b, final, t10, t11, t12, done, rfl, read_put _ _ _,
    (preserved .x1 (by decide) (by decide)).trans blr, stackFinal, zeroFinal⟩

def secondRecord (out : Address) : Region := ⟨out + 24#64, 24⟩

private theorem second_base (out : Address) (valid : (outputRegion out).Valid) :
    (out + 24#64).toNat = out.toNat + 24 := by
  have h : out.toNat + 48 ≤ 2^64 := valid
  rw [BitVec.toNat_add]
  change (out.toNat + 24) % 2^64 = _
  exact Nat.mod_eq_of_lt (by omega)

private theorem second_subset {out : Address} (valid : (outputRegion out).Valid) (a : Address)
    (inside : (secondRecord out).Contains a) : (outputRegion out).Contains a := by
  change (out + 24#64).toNat ≤ a.toNat ∧ a.toNat < (out + 24#64).toNat + 24 at inside
  rw [second_base out valid] at inside
  change out.toNat ≤ a.toNat ∧ a.toNat < out.toNat + 48
  omega

private theorem second_loan {out : Address} (valid : (outputRegion out).Valid) :
    Span (secondRecord out) (out + 24#64) 24 := by
  have h : (secondRecord out).Valid := by
    change (out + 24#64).toNat + 24 ≤ 2^64
    rw [second_base out valid]
    exact valid
  simpa only [secondRecord, BitVec.add_zero] using inside_region h (offset := 0) (width := 24)
    (by change 0 + 24 ≤ 24; decide)

private theorem earlier_byte {p : Placement} {s : Machine} {base input out sp link : Address}
    (e : Entry p s base input out sp link) (i : Nat) (hi : i < 24) :
    ∀ b, (secondRecord out).Contains b → p.physical b ≠ p.physical (out + BitVec.ofNat 64 i) := by
  intro b belongs clash
  have a := region_contains_offset (outputRegion out) e.outputValid i (by change i < 48; omega)
  have equal : b = out + BitVec.ofNat 64 i :=
    e.boundary.noOutputAlias b _ (second_subset e.outputValid b belongs) a clash
  have h : out.toNat + 48 ≤ 2^64 := e.outputValid
  have before : (out + BitVec.ofNat 64 i).toNat = out.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64),
      Nat.mod_eq_of_lt (by omega : out.toNat + i < 2^64)]
  change (out + 24#64).toNat ≤ b.toNat ∧ _ at belongs
  rw [equal, before, second_base out e.outputValid] at belongs
  omega

private theorem keep_first_record {p : Placement} {call first second : Machine}
    {input out : Address}
    (output : VarintPut.RISCV64.outputBytes p call first input out)
    (keep : ∀ i < 24, (p.view second).byteAt (out + BitVec.ofNat 64 i) =
      (p.view first).byteAt (out + BitVec.ofNat 64 i)) :
    VarintPut.RISCV64.outputBytes p call second input out := by
  constructor
  · intro i hi
    exact (keep i (by omega)).trans (output.1 i hi)
  · intro i hi
    have same := keep (8 + i) (by omega)
    rw [← address_offset out 8 i] at same
    exact same.trans (output.2 i hi)

private theorem mapped_memory {p : Placement} {s t : Machine} (mem : s.mem = t.mem) :
    p.view s = p.view t := by
  unfold Placement.view
  rw [mem]

private theorem input_unchanged {p : Placement} {s t : Machine} {base input out sp link : Address}
    (e : Entry p s base input out sp link) (frame : Outside p s t [stackRegion sp, outputRegion out])
    (offset : Nat) (fit : offset + 8 ≤ 16) :
    mappedBytes (p.view t) (input + BitVec.ofNat 64 offset) 8 =
      mappedBytes (p.view s) (input + BitVec.ofNat 64 offset) 8 := by
  apply frame.word_agree
  intro i hi r membership
  have loan : Span (inputRegion input) (input + BitVec.ofNat 64 offset) 8 := inside_region e.inputValid fit
  have loc := loan i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl <;> rintro ⟨b, member, eq⟩
  · exact e.stackInput b member _ loc eq
  · exact e.inputOutput _ loc b member eq.symm

private theorem Outside.addLoan {p : Placement} {s t : Machine} {loans : List Region}
    (f : Outside p s t loans) (r : Region) :
    Outside p s t (loans ++ [r]) :=
  fun a h => f a (fun k hk => h k (List.mem_append_left _ hk))

open Libp2p.VarintLength.RISCV64 (Site)

inductive Event where
  | wrapper (address : Address) (site : Site)
  | writer (address : Address) (site : VarintPut.RISCV64.Site)

abbrev Trace := List Event

inductive Invocation (p : Placement) (base : Address) : Machine → Trace → Machine → Prop where
  | done (s : Machine) : Invocation p base s [] s
  | localStep {s after final : Machine} {i : Fin 13} {trace : Trace} :
      fetchedStep base i s after → Invocation p base after trace final →
      Invocation p base s (.wrapper (sitePC base i) (siteAt i) :: trace) final
  | writerStep {s after final : Machine} {input out target : Address} {trace : Trace} :
      VarintPut.RISCV64.Run p s after (writer base) input out target →
      Invocation p base after trace final →
      Invocation p base s
        (((VarintPut.RISCV64.trace p s input).map
          (fun i => .writer (writer base + BitVec.ofNat 64 i.offset) i)) ++ trace) final

/-- The linked wrapper's instruction trace depends on placement and the two public words. -/
def publicTrace (base first second : Address) : Trace :=
  let wrapped := fun i : Fin 13 => Event.wrapper (sitePC base i) (siteAt i)
  let called := fun value => (VarintPut.RISCV64.callTrace value).map
    (fun i => Event.writer (writer base + BitVec.ofNat 64 i.offset) i)
  [wrapped 0, wrapped 1, wrapped 2, wrapped 3, wrapped 4] ++ called first ++
  [wrapped 5, wrapped 6, wrapped 7, wrapped 8, wrapped 9] ++ called second ++
  [wrapped 10, wrapped 11, wrapped 12]

theorem traced_execution {p : Placement} {s : Machine} {base input out sp link : Address}
    (e : Entry p s base input out sp link) :
    ∃ final trace,
      Invocation p base s trace final ∧
      trace = publicTrace base (mappedBytes (p.view s) input 8)
        (mappedBytes (p.view s) (input + 8#64) 8) ∧
      trace.length ≤ 147 ∧ Stable p s final ∧
      final.regs.get? .PC = some link ∧ final.regs.get? .x1 = some link ∧ final.regs.get? .x2 = some sp ∧
      final.regs.get? .x10 = some 0#64 ∧
      VarintPut.RISCV64.outputBytes p s final input out ∧
      VarintPut.RISCV64.outputBytes p s final (input + 8#64) (out + 24#64) ∧
      Outside p s final [stackRegion sp, outputRegion out] := by
  obtain ⟨a, b, c, d, call1, t0, t1, t2, t3, t4, stable1, image1, saved1, atSp1, proFrame, writer1⟩ :=
    prologue e
  obtain ⟨r1, run1, bytes1, frame1, pc1, _, bound1⟩ :=
    Writer.call p call1 (writer base) input out (sequential base 4) _ _ writer1
  have fixed1 := stable1.trans (Stable.fromWriter frame1.stable)
  have remain1 := saved1.afterWriter e.stackOutput e.stackValid frame1
  have sp1 : r1.regs.get? .x2 = some (privateStack sp) :=
    (frame1.stable.1.registers .x2 rfl).trans atSp1
  have code1 := e.wrapper_afterWriter image1 frame1
  have writerCode1 := VarintPut.RISCV64.Frame.image_preserved writer1.boundary frame1 writer1.loaded
  obtain ⟨f, g, h, j, call2, t5, t6, t7, t8, t9, stable2, mem2, atSp2, writer2⟩ :=
    second_setup e fixed1 remain1 code1 writerCode1 pc1 sp1
  have narrow := restrict_writer_output writer2 (second_subset e.outputValid) (second_loan e.outputValid)
  obtain ⟨r2, run2, bytes2, smallFrame, pc2, zero2, bound2⟩ :=
    Writer.call p call2 (writer base) (input + 8#64) (out + 24#64) (sequential base 9) _ _ narrow
  have frame2 := widen_writer_frame smallFrame (second_subset e.outputValid)
  have fixed2 := stable2.trans (Stable.fromWriter frame2.stable)
  have atR2 : r2.regs.get? .x2 = some (privateStack sp) :=
    (frame2.stable.1.registers .x2 rfl).trans atSp2
  have agree2 := mapped_memory (p := p) mem2
  have preserve2 : Saved p call2 input out sp link := by
    constructor
    · rw [agree2]; exact remain1.inputWord
    · rw [agree2]; exact remain1.outputWord
    · rw [agree2]; exact remain1.linkWord
  have remain2 := preserve2.afterWriter e.stackOutput e.stackValid frame2
  have code2 := e.wrapper_afterWriter (by rw [agree2]; exact code1) frame2
  obtain ⟨k, l, final, t10, t11, t12, fixed, memFinal, ret, ra, stack, zero⟩ :=
    epilogue e fixed2 remain2 code2 pc2 atR2 zero2
  let finishing := Invocation.localStep (p := p) t10 (Invocation.localStep t11 (Invocation.localStep t12 (.done _)))
  let write2 := Invocation.writerStep run2 finishing
  let middle := Invocation.localStep t5 (Invocation.localStep t6
    (Invocation.localStep t7 (Invocation.localStep t8 (Invocation.localStep t9 write2))))
  let write1 := Invocation.writerStep run1 middle
  let start := Invocation.localStep t0 (Invocation.localStep t1
    (Invocation.localStep t2 (Invocation.localStep t3 (Invocation.localStep t4 write1))))
  have frameCall1 := proFrame.addLoan (outputRegion out)
  have frameCall2 := frameCall1.trans
    ((Outside.ofWriter frame1 (List.mem_cons_of_mem _ List.mem_cons_self)).trans (Outside.same mem2))
  have frameFinal := frameCall2.trans
    ((Outside.ofWriter frame2 (List.mem_cons_of_mem _ List.mem_cons_self)).trans (Outside.same memFinal))
  have firstVal : mappedBytes (p.view call1) input 8 = mappedBytes (p.view s) input 8 := by
    simpa only [BitVec.add_zero] using input_unchanged e frameCall1 0 (by decide)
  have secondVal : mappedBytes (p.view call2) (input + 8#64) 8 = mappedBytes (p.view s) (input + 8#64) 8 :=
    input_unchanged e frameCall2 8 (by decide)
  have agreeFinal := mapped_memory (p := p) memFinal
  have first : VarintPut.RISCV64.outputBytes p call1 final input out := by
    apply keep_first_record bytes1
    intro i hi
    rw [agreeFinal, smallFrame.view_outside]
    · rw [agree2]
    · exact earlier_byte e i hi
  have out1 : VarintPut.RISCV64.outputBytes p s final input out := by
    unfold VarintPut.RISCV64.outputBytes VarintPut.RISCV64.bytes at first ⊢
    rw [firstVal] at first
    exact first
  have out2 : VarintPut.RISCV64.outputBytes p s final (input + 8#64) (out + 24#64) := by
    unfold VarintPut.RISCV64.outputBytes VarintPut.RISCV64.bytes at bytes2 ⊢
    rw [secondVal] at bytes2
    rw [agreeFinal]
    exact bytes2
  refine ⟨final, _, start, ?_, ?_, fixed, ret, ra, stack, zero, out1, out2, frameFinal⟩
  · unfold publicTrace VarintPut.RISCV64.trace
    rw [firstVal, secondVal]
    simp only [List.cons_append, List.nil_append, List.append_assoc]
  · simp only [List.length_cons, List.length_append, List.length_map, List.length_nil]
    omega

end Libp2p.MplexHeader.RISCV64
