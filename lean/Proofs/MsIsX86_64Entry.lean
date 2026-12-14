import Proofs.MsIsX86_64Compose
import Proofs.ByteComparisonX86_64Matched
import Proofs.MsIsX86_64Descriptor

namespace Libp2p.MsIs.X86_64

open X86 Discv5.Baseline
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree readWord_disjoint)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

def leftRegion (s : Cpu) : Region := ⟨leftBase s, bufferBytes⟩
def jobRegion (s : Cpu) : Region := ⟨job s, 48⟩
def linkRegion (s : Cpu) : Region := ⟨callStack s, 8⟩
def nestedLink (s : Cpu) : Region := ⟨(frame s).base, 8⟩

theorem partRegion {whole : Region} (wholeFit : whole.Valid) (off n : Nat)
    (fits : off + n ≤ whole.size) :
    let r : Region := ⟨whole.base + BitVec.ofNat 64 off, n⟩
    r.Valid ∧ ∀ a, r.Contains a → whole.Contains a := by
  change whole.base.toNat + whole.size ≤ 2^64 at wholeFit
  by_cases atEnd : whole.base.toNat + off = 2^64
  · have zero : n = 0 := by omega
    subst n
    simp only [Region.Valid, Region.Contains, Nat.add_zero]
    exact ⟨by omega, fun a h => False.elim (Nat.not_lt_of_ge h.1 h.2)⟩
  · have addr : (whole.base + BitVec.ofNat 64 off).toNat = whole.base.toNat + off := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off < 2^64 by
        have low := whole.base.isLt
        omega), Nat.mod_eq_of_lt (by omega)]
    simp only [Region.Valid, Region.Contains, addr]
    exact ⟨by omega, fun a h => ⟨by omega, by omega⟩⟩

theorem jobPart {base : Val} {s : Cpu} (e : Entry base s) :
    (jobRegion s).Valid ∧ ∀ a, (jobRegion s).Contains a → (frame s).Contains a := by
  change (⟨job s, 48⟩ : Region).Valid ∧ _
  have addr : job s = (frame s).base + BitVec.ofNat 64 24 := by
    exact (frameOffset s 24 (by decide)).symm
  unfold jobRegion
  rw [addr]
  exact partRegion (frame_valid e) 24 48 (by change 24 + 48 ≤ 88; decide)

theorem linkPart {base : Val} {s : Cpu} (e : Entry base s) :
    (linkRegion s).Valid ∧ ∀ a, (linkRegion s).Contains a → (frame s).Contains a := by
  have addr : callStack s = (frame s).base + BitVec.ofNat 64 16 := by
    exact (frameOffset s 16 (by decide)).symm
  unfold linkRegion
  rw [addr]
  exact partRegion (frame_valid e) 16 8 (by change 16 + 8 ≤ 88; decide)

theorem innerPart {base : Val} {s : Cpu} (e : Entry base s) :
    (nestedLink s).Valid ∧ ∀ a, (nestedLink s).Contains a → (frame s).Contains a := by
  simpa [nestedLink, BitVec.add_zero] using partRegion (frame_valid e) 0 8 (by change 0 + 8 ≤ 88; decide)

theorem leftPart {base : Val} {s : Cpu} (e : Entry base s) :
    (leftRegion s).Valid ∧ ∀ a, (leftRegion s).Contains a → (recordRegion s).Contains a :=
  partRegion e.recordValid 24 bufferBytes (by change 24 + 136 ≤ 160; decide)

theorem jobVsLink (s : Cpu) : Disjoint (job s) 48 (nestedLink s).base 8 := by
  intro a j l
  have j' : Span ((frame s).base + BitVec.ofNat 64 8) 64 a := by
    have eq : job s = (frame s).base + BitVec.ofNat 64 8 + BitVec.ofNat 64 16 := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (frameOffset s 24 (by decide)).symm
    rw [eq] at j
    exact subspan (by decide : 16 + 48 ≤ 64) j
  exact MplexHeader.partition (left := 8) (right := 64) (by decide) a l j'

theorem linkVsLink (s : Cpu) : Disjoint (callStack s) 8 (nestedLink s).base 8 := by
  intro a j l
  have j' : Span ((frame s).base + BitVec.ofNat 64 8) 16 a := by
    have eq : callStack s = (frame s).base + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (frameOffset s 16 (by decide)).symm
    rw [eq] at j
    exact subspan (by decide : 8 + 8 ≤ 16) j
  exact MplexHeader.partition (left := 8) (right := 16) (by decide) a l j'

theorem compareStack (s : Cpu) :
    ByteComparison.X86_64.callSlot (calleeInput base s) = (nestedLink s).base := by
  change (s.regs.rsp - 64#64) - 16#64 = s.regs.rsp - 80#64
  rw [BitVec.sub_sub]
  rfl

theorem codeTop (base : Val) :
    (⟨callee base, ByteComparison.x86Bytes.length⟩ : Region) ∈ codeRegions base := by simp [codeRegions]

theorem codeInner (base : Val) :
    (⟨ByteComparison.X86_64.callee (callee base), ByteEquality.X86_64.image.length⟩ : Region) ∈
      codeRegions base := by simp [codeRegions]

theorem codeOrder {base : Val} {s : Cpu} (e : Entry base s) :
    (⟨base, image.length⟩ : Region).Disjoint ⟨callee base, ByteComparison.x86Bytes.length⟩ ∧
    (⟨base, image.length⟩ : Region).Disjoint
      ⟨ByteComparison.X86_64.callee (callee base), ByteEquality.X86_64.image.length⟩ ∧
    (⟨callee base, ByteComparison.x86Bytes.length⟩ : Region).Disjoint
      ⟨ByteComparison.X86_64.callee (callee base), ByteEquality.X86_64.image.length⟩ := by
  have checked := e.codeDisjoint
  simpa [codeRegions, and_assoc] using checked

theorem compareOffset {base : Val} {s : Cpu} (e : Entry base s)
    (i : ByteComparison.X86_64.Site) :
    (⟨callee base, ByteComparison.x86Bytes.length⟩ : Region).Contains
      (ByteComparison.X86_64.sitePC (callee base) i) := by
  have fits : ∀ i : ByteComparison.X86_64.Site,
      ByteComparison.X86_64.offsets[i.val] < ByteComparison.x86Bytes.length := by decide +kernel
  exact span_contains (e.validCode _ (codeTop base))
    ⟨ByteComparison.X86_64.offsets[i.val], fits i, rfl⟩

theorem equalOffset {base : Val} {s : Cpu} (e : Entry base s)
    (i : ByteEquality.X86_64.Site) :
    (⟨ByteComparison.X86_64.callee (callee base), ByteEquality.X86_64.image.length⟩ : Region).Contains
      (ByteEquality.X86_64.sitePC (ByteComparison.X86_64.callee (callee base)) i) := by
  have fits : ∀ i : ByteEquality.X86_64.Site,
      ByteEquality.X86_64.offsets[i.val] < ByteEquality.X86_64.image.length := by decide +kernel
  exact span_contains (e.validCode _ (codeInner base))
    ⟨ByteEquality.X86_64.offsets[i.val], fits i, rfl⟩

theorem returnInWrapper {base : Val} {s : Cpu} (e : Entry base s) :
    (⟨base, image.length⟩ : Region).Contains (resume base) := by
  have listed : (⟨base, image.length⟩ : Region) ∈ codeRegions base := by simp [codeRegions]
  exact span_contains (e.validCode _ listed) ⟨87, by change 87 < image.length; decide, rfl⟩

theorem decodedCallImage {base : Val} {s : Cpu} (e : Entry base s) :
    ByteComparison.X86_64.ImageLoaded (callee base) (callMemory base s) := by
  have keep := memoryCallAgree e (e.validCode _ (codeTop base))
    (List.mem_append_right _ (codeTop base))
  unfold ByteComparison.X86_64.ImageLoaded ByteComparison.X86_64.memoryImage at *
  refine Eq.trans ?_ e.compare
  apply List.map_congr_left
  intro i inside
  rw [keep _ ⟨i, List.mem_range.mp inside, rfl⟩]

theorem separateNested {base : Val} {s : Cpu} {r : Region} (e : Entry base s)
    (valid : r.Valid)
    (listed : r ∈ [recordRegion s, countRegion s, rightRegion s, resultRegion s] ++ codeRegions base) :
    Disjoint r.base r.size (nestedLink s).base 8 := by
  intro a fromR fromLink
  exact e.framePrivate r listed a
    ((innerPart e).2 a (span_contains (innerPart e).1 fromLink))
    (span_contains valid fromR)

theorem nestedEntryImage {base : Val} {s : Cpu} (e : Entry base s) :
    ByteEquality.X86_64.ImageLoaded (ByteComparison.X86_64.callee (callee base))
      (ByteComparison.X86_64.leafInput (callee base) (calleeInput base s)).mem := by
  let r : Region := ⟨ByteComparison.X86_64.callee (callee base), ByteEquality.X86_64.image.length⟩
  have listed : r ∈ codeRegions base := codeInner base
  have valid := e.validCode r listed
  have keep := memoryCallAgree e valid (List.mem_append_right _ listed)
  have protectedRegion := separateNested e valid (List.mem_append_right _ listed)
  have agree : Agree (ByteComparison.X86_64.leafInput (callee base) (calleeInput base s)).mem
      s.mem r.base r.size := by
    change Agree ((callMemory base s).writeSize .q (ByteComparison.X86_64.callSlot (calleeInput base s))
      (ByteComparison.X86_64.sitePC (callee base) 21)) s.mem r.base r.size
    rw [compareStack]
    exact keep.writeWord protectedRegion
  unfold ByteEquality.X86_64.ImageLoaded ByteEquality.X86_64.memoryImage at *
  refine Eq.trans ?_ e.bytes
  apply List.map_congr_left
  intro i inside
  rw [agree _ ⟨i, List.mem_range.mp inside, rfl⟩]

theorem nestedDescriptor (base : Val) (s : Cpu) :
    ByteEquality.X86_64.descriptor (ByteComparison.X86_64.leafInput (callee base) (calleeInput base s)) =
      ByteEquality.X86_64.descriptor (calleeInput base s) := by
  have keep (i : Nat) (valid : i + 8 ≤ 48) :
      (ByteComparison.X86_64.leafInput (callee base) (calleeInput base s)).mem.readSize .q
        (job s + BitVec.ofNat 64 i) = (callMemory base s).readSize .q (job s + BitVec.ofNat 64 i) := by
    change ((callMemory base s).writeSize .q
      (ByteComparison.X86_64.callSlot (calleeInput base s)) _).readSize .q _ = _
    rw [compareStack]
    exact readWord_disjoint _ _ _ _ (fun a d l => jobVsLink s a (subspan valid d) l)
  have first := keep 0 (by decide)
  rw [BitVec.add_zero] at first
  change ByteEquality.X86_64.Descriptor.mk _ _ _ _ _ =
    ByteEquality.X86_64.Descriptor.mk _ _ _ _ _
  exact congr (congr (congr (congr (congrArg ByteEquality.X86_64.Descriptor.mk first)
    (keep 8 (by decide))) (keep 16 (by decide))) (keep 24 (by decide))) (keep 32 (by decide))

theorem nestedInputs {base : Val} {s : Cpu} (small : (count s).toNat ≤ maximumComparedBytes) :
    let v := ByteComparison.X86_64.leafInput (callee base) (calleeInput base s)
    ByteEquality.X86_64.leftRegion v = leftRegion s ∧
      ByteEquality.X86_64.rightRegion v = rightRegion s := by
  dsimp only
  unfold ByteEquality.X86_64.leftRegion ByteEquality.X86_64.rightRegion
  rw [nestedDescriptor, callDescriptor]
  exact ⟨rfl, by simp [rightRegion, small, ByteComparison.X86_64.leafInput, calleeInput]⟩

theorem leftAlign {base : Val} {s : Cpu} (e : Entry base s) :
    (leftBase s).toNat % 8 = 0 := by
  change (s.regs.rdi + 24#64).toNat % 8 = 0
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod,
    e.recordAligned]
  rfl

theorem frameAligned {base : Val} {s : Cpu} (e : Entry base s) :
    (nestedLink s).base.toNat % 16 = 8 ∧ (job s).toNat % 8 = 0 := by
  change (s.regs.rsp - 80#64).toNat % 16 = 8 ∧ (s.regs.rsp - 56#64).toNat % 8 = 0
  have lo80 : (80#64 : Val) ≤ s.regs.rsp := e.stackLower
  have lo56 : (56#64 : Val) ≤ s.regs.rsp := by
    have lo := e.stackLower
    change 56 ≤ s.regs.rsp.toNat
    omega
  rw [BitVec.toNat_sub_of_le lo80, BitVec.toNat_sub_of_le lo56]
  have rem := e.stackAligned
  change s.regs.rsp.toNat % 16 = 8 at rem
  change 80 ≤ s.regs.rsp.toNat at lo80
  change (s.regs.rsp.toNat - 80) % 16 = 8 ∧ (s.regs.rsp.toNat - 56) % 8 = 0
  omega

theorem finishPosition {base : Val} {s : Cpu} (e : Entry base s) :
    canonical (resume base) = true :=
  e.canonicalCode _ (by simp [codeRegions] : (⟨base, image.length⟩ : Region) ∈ codeRegions base)
    _ (returnInWrapper e)

theorem nestedEntry {base : Val} {s : Cpu} (e : Entry base s)
    (small : (count s).toNat ≤ maximumComparedBytes) :
    ByteEntry (ByteComparison.X86_64.callee (callee base))
      (ByteComparison.X86_64.leafInput (callee base) (calleeInput base s)) := by
  let compare := callee base
  let leaf := ByteComparison.X86_64.callee compare
  let v := ByteComparison.X86_64.leafInput compare (calleeInput base s)
  let text : Region := ⟨leaf, ByteEquality.X86_64.image.length⟩
  have imageFit := e.validCode text (codeInner base)
  have outside (i : ByteEquality.X86_64.Site) :
      ByteComparison.X86_64.sitePC compare 21 ≠ ByteEquality.X86_64.sitePC leaf i := by
    intro same
    exact (codeOrder e).2.2 _ (compareOffset e 21) (same.symm ▸ equalOffset e i)
  have outJob : (resultRegion s).Disjoint (jobRegion s) :=
    fun a o j => e.framePrivate (resultRegion s) (by simp) a ((jobPart e).2 a j) o
  have outLeft : (resultRegion s).Disjoint (leftRegion s) :=
    fun a o l => e.resultPrivate (recordRegion s) (by simp) a o ((leftPart e).2 a l)
  have outRight : (resultRegion s).Disjoint (rightRegion s) :=
    e.resultPrivate (rightRegion s) (by simp)
  have outputs : ByteEquality.X86_64.resultRegion v = resultRegion s := rfl
  have leafJob : ByteEquality.X86_64.jobRegion v = ⟨job s, 40⟩ := rfl
  have left := (nestedInputs (base := base) (s := s) small).1
  have right := (nestedInputs (base := base) (s := s) small).2
  have sp : v.regs.rsp = (nestedLink s).base := compareStack s
  have jobShort := partRegion (jobPart e).1 0 40 (by change 0 + 40 ≤ 48; decide)
  change (⟨job s + BitVec.ofNat 64 0, 40⟩ : Region).Valid ∧
    (∀ a, (⟨job s + BitVec.ofNat 64 0, 40⟩ : Region).Contains a → (jobRegion s).Contains a) at jobShort
  simp only [BitVec.add_zero] at jobShort
  refine {
    pc := ?_, live := e.live, imageLoaded := nestedEntryImage e
    branchPC := fun i => e.canonicalCode text (codeInner base) _ (equalOffset e i)
    returnCanonical := ?_, returnOutside := ?_, stackAlign := ?_, jobAlign := (frameAligned e).2
    leftAlign := leftAlign e, rightAlign := e.rightAligned, resultAlign := e.resultAligned
    jobFit := leafJob.symm ▸ jobShort.1
    leftFit := left.symm ▸ (leftPart e).1
    rightFit := right.symm ▸ e.rightValid
    resultFit := outputs.symm ▸ e.resultValid
    stackFit := ?_, outputApartJob := ?_, outputApartLeft := ?_, outputApartRight := ?_
    codeApart := ?_, returnApart := ?_ }
  · change leaf = ByteEquality.X86_64.sitePC leaf 0
    unfold ByteEquality.X86_64.sitePC
    exact (BitVec.add_zero _).symm
  · rw [ByteComparison.X86_64.leaf_return]
    exact e.canonicalCode _ (codeTop base) _ (compareOffset e 21)
  · rw [ByteComparison.X86_64.leaf_return]
    exact outside
  · rw [sp]
    exact (frameAligned e).1
  · change (⟨v.regs.rsp, 8⟩ : Region).Valid
    rw [sp]
    exact (innerPart e).1
  · rw [outputs, leafJob]
    exact fun a o j => outJob a o (jobShort.2 a j)
  · rw [outputs, left]
    exact outLeft
  · rw [outputs, right]
    exact outRight
  · change ByteEquality.X86_64.CodeApart leaf s.regs.rcx
    intro i inText j inOut collision
    apply e.resultPrivate text (List.mem_append_right _ (codeInner base)) _ _
      (span_contains imageFit ⟨i, inText, rfl⟩)
    exact span_contains e.resultValid ⟨j, inOut, collision⟩
  · change ByteEquality.X86_64.ReturnApart v.regs.rsp s.regs.rcx
    rw [sp]
    intro i inFrame j inOut collision
    apply e.framePrivate (resultRegion s) (by simp) _
      ((innerPart e).2 _ (span_contains (innerPart e).1 ⟨i, inFrame, rfl⟩))
    exact span_contains e.resultValid ⟨j, inOut, collision⟩

theorem compareEntry {base : Val} {s : Cpu} (e : Entry base s)
    (small : (count s).toNat ≤ maximumComparedBytes) :
    Compare (callee base) (calleeInput base s) := by
  let cmp := callee base
  let u := calleeInput base s
  let leaf := ByteComparison.X86_64.callee cmp
  let text : Region := ⟨cmp, ByteComparison.x86Bytes.length⟩
  have argRegions :
      ByteEquality.X86_64.leftRegion u = leftRegion s ∧
      ByteEquality.X86_64.rightRegion u = rightRegion s := by
    have nested := nestedInputs (base := base) (s := s) small
    constructor
    · rw [← nested.1]
      unfold ByteEquality.X86_64.leftRegion
      rw [nestedDescriptor]
      rfl
    · rw [← nested.2]
      unfold ByteEquality.X86_64.rightRegion
      rw [nestedDescriptor]
      rfl
  have outText := resultDisjoint e (r := text) (List.mem_append_right _ (codeTop base))
    (e.validCode text (codeTop base))
  have rightBound : Disjoint s.regs.rsi (rightRegion s).size (nestedLink s).base 8 :=
    separateNested e e.rightValid (by simp)
  have leftBound : Disjoint (leftBase s) bufferBytes (nestedLink s).base 8 := by
    intro a left nested
    have keep := separateNested e e.recordValid (by simp)
    exact keep a (subspan (show 24 + bufferBytes ≤ 160 by decide) left) nested
  have outsideReturn : Disjoint (linkRegion s).base (linkRegion s).size s.regs.rcx 8 := by
    intro a u0 u1
    exact e.framePrivate (resultRegion s) (by simp) a
      ((linkPart e).2 a (span_contains (linkPart e).1 u0)) (span_contains e.resultValid u1)
  refine {
    pc := ?_, live := e.live, image := decodedCallImage e
    canonicalPC := fun i => e.canonicalCode text (codeTop base) _ (compareOffset e i)
    canonicalCallee := ?_, canonicalReturn := ?_, outside := ?_, outsideCallee := ?_
    leaf := nestedEntry e small, descriptorFit := (jobPart e).1, returnFit := (linkPart e).1
    slotApartImage := ?_, slotApartJob := ?_, slotApartLeft := ?_, slotApartRight := ?_
    slotApartReturn := ?_, outApartImage := outText, outApartReturn := outsideReturn }
  · change cmp = ByteComparison.X86_64.sitePC cmp 0
    exact (BitVec.add_zero _).symm
  · have atStart : ByteEquality.X86_64.sitePC leaf 0 = leaf := BitVec.add_zero _
    have member := equalOffset e 0
    change ({ base := leaf, size := ByteEquality.X86_64.image.length } : Region).Contains
      (ByteEquality.X86_64.sitePC leaf 0) at member
    rw [atStart] at member
    exact e.canonicalCode _ (codeInner base) _ member
  · change canonical ((callMemory base s).readSize .q (callStack s)) = true
    rw [returnCall]
    exact finishPosition e
  · intro i
    change (callMemory base s).readSize .q (callStack s) ≠ ByteComparison.X86_64.sitePC cmp i
    rw [returnCall]
    intro same
    exact (codeOrder e).1 _ (returnInWrapper e) (same.symm ▸ compareOffset e i)
  · intro i
    change (callMemory base s).readSize .q (callStack s) ≠ ByteEquality.X86_64.sitePC leaf i
    rw [returnCall]
    intro same
    exact (codeOrder e).2.1 _ (returnInWrapper e) (same.symm ▸ equalOffset e i)
  · rw [compareStack]
    exact separateNested e (e.validCode text (codeTop base)) (List.mem_append_right _ (codeTop base))
  · rw [compareStack]
    exact jobVsLink s
  · change Disjoint (leftBase s) (ByteEquality.X86_64.leftRegion u).size
      (ByteComparison.X86_64.callSlot u) 8
    rw [argRegions.1, compareStack]
    exact leftBound
  · change Disjoint s.regs.rsi (ByteEquality.X86_64.rightRegion u).size
      (ByteComparison.X86_64.callSlot u) 8
    rw [argRegions.2, compareStack]
    exact rightBound
  · rw [compareStack]
    exact linkVsLink s

theorem compareEntryFromGeometry {base : Val} {u v : Cpu}
    (same : ByteComparison.X86_64.LeafGeometry u v) (input : Compare base v)
    (pc : u.rip = ByteComparison.X86_64.sitePC base 0) (live : u.ms = none) :
    Compare base u := by
  have stack : ByteComparison.X86_64.callSlot u = ByteComparison.X86_64.callSlot v := by
    simp only [ByteComparison.X86_64.callSlot, same.stack]
  have ret : ByteComparison.X86_64.returnAddress u = ByteComparison.X86_64.returnAddress v := by
    simp only [ByteComparison.X86_64.returnAddress, same.memory, same.stack]
  have leaf : ByteComparison.X86_64.LeafGeometry
      (ByteComparison.X86_64.leafInput base u) (ByteComparison.X86_64.leafInput base v) := by
    refine ⟨?_, same.jobBase, same.leftBase, same.rightBase, same.resultBase, stack⟩
    simp only [ByteComparison.X86_64.leafInput, ByteComparison.X86_64.savedMemory, same.memory, stack]
  have left : ByteEquality.X86_64.leftRegion u = ByteEquality.X86_64.leftRegion v := by
    simp only [ByteEquality.X86_64.leftRegion, same.leftBase, same.job]
  have right : ByteEquality.X86_64.rightRegion u = ByteEquality.X86_64.rightRegion v := by
    simp only [ByteEquality.X86_64.rightRegion, same.rightBase, same.job]
  refine {
    pc := pc, live := live, image := same.memory.symm ▸ input.image
    canonicalPC := input.canonicalPC, canonicalCallee := input.canonicalCallee
    canonicalReturn := ret.symm ▸ input.canonicalReturn
    outside := fun i => ret.symm ▸ input.outside i
    outsideCallee := fun i => ret.symm ▸ input.outsideCallee i
    leaf := leaf.entry input.leaf (BitVec.add_zero _).symm live
    descriptorFit := ?_, returnFit := ?_, slotApartImage := stack.symm ▸ input.slotApartImage
    slotApartJob := ?_, slotApartLeft := ?_, slotApartRight := ?_, slotApartReturn := ?_
    outApartImage := ?_, outApartReturn := ?_ }
  · rw [same.jobBase]; exact input.descriptorFit
  · rw [same.stack]; exact input.returnFit
  · rw [same.jobBase, stack]; exact input.slotApartJob
  · rw [same.leftBase, left, stack]; exact input.slotApartLeft
  · rw [same.rightBase, right, stack]; exact input.slotApartRight
  · rw [same.stack, stack]; exact input.slotApartReturn
  · rw [same.resultBase]; exact input.outApartImage
  · rw [same.stack, same.resultBase]; exact input.outApartReturn

end Libp2p.MsIs.X86_64
