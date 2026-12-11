import Proofs.MplexHeaderRISCV64Boundary

namespace Libp2p.MplexHeader.RISCV64

variable [placement : CallPlacement]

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
  targetOutsideWrapper : ∀ i : Fin 13, sitePC base i ≠ target
  targetOutsideWriter : ∀ site ∈ VarintPut.RISCV64.sites,
    writer base + BitVec.ofNat 64 site.offset ≠ target
  firstContinuation : Sail.BitVec.access (sequential base 4) 0 = 0#1
  secondContinuation : Sail.BitVec.access (sequential base 9) 0 = 0#1
  firstOutside : ∀ site ∈ VarintPut.RISCV64.sites,
    writer base + BitVec.ofNat 64 site.offset ≠ sequential base 4
  secondOutside : ∀ site ∈ VarintPut.RISCV64.sites,
    writer base + BitVec.ofNat 64 site.offset ≠ sequential base 9

omit placement in
theorem read_link (s : Machine) (target : Address) (link : s.regs.get? .x1 = some target) :
    (rX_bits (.Regidx 1)).run s = .ok target s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x1 target link]

omit placement in
theorem read_input (s : Machine) (input : Address) (pointer : s.regs.get? .x10 = some input) :
    (rX_bits (.Regidx 10)).run s = .ok input s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x10 input pointer]

omit placement in
theorem read_output (s : Machine) (out : Address) (pointer : s.regs.get? .x11 = some out) :
    (rX_bits (.Regidx 11)).run s = .ok out s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 out pointer]

omit placement in
theorem inside_region {r : Region} (valid : r.Valid) {offset width : Nat}
    (bound : offset + width ≤ r.size) : Span r (r.base + BitVec.ofNat 64 offset) width := by
  intro i hi
  rw [address_offset]
  exact region_contains_offset r valid _ (by omega)

omit placement in
theorem stack_alignment {sp : Address} (aligned : sp.toNat % 16 = 0) :
    (privateStack sp).toNat % 16 = 0 := by
  rw [privateStack, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64)]
  change (sp.toNat + 18446744073709551584) % 16 = 0
  omega

omit placement in
theorem aligned_stack_lane {sp : Address} (aligned : sp.toNat % 16 = 0)
    (offset : Nat) (multiple : offset % 8 = 0) :
    (privateStack sp + BitVec.ofNat 64 offset).toNat % 8 = 0 := by
  have inherited := stack_alignment aligned
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), BitVec.toNat_ofNat]
  rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), multiple, Nat.add_zero, Nat.mod_mod]
  omega

omit placement in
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

theorem wrapper_extent : image.length ≤ executableExtent := by
  rw [image_length]
  decide +kernel
omit placement in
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
    by
      have positions : index.val = 0 ∨ index.val = 1 ∨ index.val = 2 ∨ index.val = 3 ∨
          index.val = 4 ∨ index.val = 5 ∨ index.val = 6 ∨ index.val = 7 ∨ index.val = 8 ∨
          index.val = 9 ∨ index.val = 10 ∨ index.val = 11 := by omega
      rcases positions with h | h | h | h | h | h | h | h | h | h | h | h <;> simp only [h] <;> rfl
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

theorem CallStage.enterFirstWriter {p : Placement} {s t : Machine} {base input out sp link : Address}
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

theorem saved_preamble {p : Placement} {s t : Machine} {base input out sp link : Address}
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

omit placement in
theorem Outside.same {p : Placement} {s t : Machine} {loans : List Region} (mem : t.mem = s.mem) :
    Outside p s t loans := by
  intro a _
  rw [mem]

omit placement in
theorem Outside.trans {p : Placement} {s t u : Machine} {loans : List Region}
    (first : Outside p s t loans) (second : Outside p t u loans) : Outside p s u loans :=
  fun a h => (second a h).trans (first a h)

omit placement in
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

omit placement in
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

theorem preamble_frame {p : Placement} {s t : Machine} {base input out sp link : Address}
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

end Libp2p.MplexHeader.RISCV64
