import Proofs.ObservedRISCV64Boundary

namespace Libp2p.Observed.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintPut.RISCV64 (Machine executeScalar aligned_offset applyPeerWrites)

/-- A mapped bounded replay shares this fixed loading and RAM boundary. -/
structure Invocation (p : Placement) (s : Machine) (base : Address)
    (inputs : List Region) (output : Region) : Prop where
  boundary : Boundary p s base inputs output
  code : (⟨base, executableExtent⟩ : Region).Valid
  loaded : ImageMapped (p.view s) base
  even : base.toNat % 2 = 0

private def loadSite : Fin sites.length := ⟨17, by decide⟩
private def storeSite : Fin sites.length := ⟨18, by decide⟩

private theorem prepared_read {base : Address} {t : Machine} (idx : Fin sites.length)
    (r : Register) (v : RegisterType r) (known : t.regs.get? r = some v) (apart : r ≠ .nextPC) :
    (prepared base idx t).regs.get? r = some v := by
  exact (read_put_other _ _ _ _ apart).trans known

theorem Frame.input_byte {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (source : Address) (contained : ∃ r ∈ inputs, Span r source 1) :
    mappedBytes (p.view t) source 1 = mappedBytes (p.view s) source 1 := by
  obtain ⟨region, listed, readable⟩ := contained
  have byteIn : region.Contains source := by simpa using readable 0 (by decide)
  change (((p.view t).byteAt source).setWidth 8 : BitVec 8) = _
  rw [frame.view_outside source (fun b loan => boundary.separateInput b loan region listed source byteIn)]
  rfl

/-- The input byte load fetches, decodes and advances at the copy-loop head. -/
theorem loop_load {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (call : Invocation p s base inputs output)
    (frame : Frame p output s t) (atPC : t.regs.get? .PC = some (base + 52#64))
    (source : Address) (ptr : t.regs.get? .x13 = some source)
    (contained : ∃ r ∈ inputs, Span r source 1) :
    let byte := mappedBytes (p.view s) source 1
    let after := writeAdvanced base loadSite t .x14 (byte.zeroExtend 64)
    ObservedReplay base (PeerSafe p base inputs output) t [siteAt loadSite] [⟨source, 1, false⟩] after ∧ Frame p output s after := by
  refine ⟨?_, ((frame.prepared base loadSite).put .x14 _ rfl).put .PC _ rfl⟩
  have access : dataAccess (siteAt loadSite) t = some ⟨source, 1, false⟩ := by
    have h := dataAccess_load (site := siteAt loadSite) (imm := 0) (dst := .Regidx 14)
      (unsigned := true) (width := 1) rfl (read_argument t .x13 source ptr)
    simpa only [show sign_extend (m := 64) (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero] using h
  apply ObservedReplay.one _ access
  apply frame.closedRegister call.boundary call.code call.loaded call.even loadSite atPC .x14 _ (by decide)
  intro writes safe u stable
  have known : u.regs.get? .x13 = some source := by
    rw [prepared_regs_peers]
    exact prepared_read loadSite .x13 source ptr (by decide)
  have read := read_argument u .x13 source known
  obtain ⟨status, mode, statusReg, mp, user, trans⟩ := call.boundary.dataProfile u stable
  have ram := (call.boundary.readByte u stable source contained).ordinary
  have unmasked := call.boundary.readUnmaskedByte u stable source contained
  have vmem := input_vmem_byte_from_RAM (.Regidx 13) source 0 status mode statusReg mp user trans
    ram read (BitVec.add_zero _) unmasked
  have same : mappedBytes (p.view u) source 1 = mappedBytes (p.view s) source 1 := by
    rw [show p.view u = p.view (applyPeerWrites t writes) from rfl, mapped_input_peerWrites contained writes safe]
    exact frame.input_byte call.boundary source contained
  rw [same] at vmem
  exact execute_read_octet u _ vmem

/-- The following byte store updates exactly the corresponding output cell. -/
theorem loop_store {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (call : Invocation p s base inputs output)
    (frame : Frame p output s t) (atPC : t.regs.get? .PC = some (base + 56#64))
    (destination : Address) (ptr : t.regs.get? .x12 = some destination)
    (word : BitVec 64) (data : t.regs.get? .x14 = some word) (inside : output.Contains destination) :
    let after := put (Libp2p.VarintPut.RISCV64.patchByte (prepared base storeSite t) (p.physical destination)
      (word.truncate 8)) .PC (sequentialTarget base storeSite)
    ObservedReplay base (PeerSafe p base inputs output) t [siteAt storeSite] [⟨destination, 1, true⟩] after ∧ Frame p output s after := by
  refine ⟨?_, (((frame.prepared base storeSite).patch destination _ inside
    (call.boundary.ordinaryOutput _ inside)).put .PC _ rfl)⟩
  have access : dataAccess (siteAt storeSite) t = some ⟨destination, 1, true⟩ := by
    have h := dataAccess_store (site := siteAt storeSite) (imm := 0) (src := .Regidx 14) (width := 1)
      rfl (read_argument t .x12 destination ptr)
    simpa only [show sign_extend (m := 64) (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero] using h
  apply ObservedReplay.one _ access
  apply frame.closedByteStore call.boundary call.code call.loaded call.even storeSite atPC destination _ inside
  intro writes _ u stable
  have target : u.regs.get? .x12 = some destination := by
    rw [prepared_regs_peers]
    exact prepared_read storeSite .x12 destination ptr (by decide)
  have value : u.regs.get? .x14 = some word := by
    rw [prepared_regs_peers]
    exact prepared_read storeSite .x14 word data (by decide)
  have dst := read_argument u .x12 destination target
  have src := read_argument u .x14 word value
  have ram := call.boundary.write u stable destination inside
  have write := output_byte_vmem_from_RAM (byte := word.truncate 8) ram dst (BitVec.add_zero _)
  exact execute_store_byte u _ (.Regidx 14) word 0 src write

private def source_stepSite : Fin sites.length := ⟨19, by decide⟩

theorem loop_source_step {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (call : Invocation p s base inputs output)
    (frame : Frame p output s t) (atPC : t.regs.get? .PC = some (base + 60#64))
    (value : Address) (known : t.regs.get? .x13 = some value) :
    let after := writeAdvanced base source_stepSite t .x13 (value + 1#64)
    ObservedReplay base (PeerSafe p base inputs output) t [siteAt source_stepSite] [] after ∧ Frame p output s after := by
  refine ⟨?_, ((frame.prepared base source_stepSite).put .x13 _ rfl).put .PC _ rfl⟩
  apply ObservedReplay.one _ (dataAccess_none t (show NoData (siteAt source_stepSite) from trivial))
  apply frame.closedRegister call.boundary call.code call.loaded call.even source_stepSite atPC .x13 _ (by decide)
  intro writes _ u _
  have valueReg : u.regs.get? .x13 = some value := by
    rw [prepared_regs_peers]
    exact prepared_read source_stepSite .x13 value known (by decide)
  exact execute_addi u _ _ _ (1 : BitVec 12) value (read_argument u .x13 value valueReg)
    (write_argument u .x13 (value + (1 : BitVec 64)))

private def destination_stepSite : Fin sites.length := ⟨20, by decide⟩

theorem loop_destination_step {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (call : Invocation p s base inputs output)
    (frame : Frame p output s t) (atPC : t.regs.get? .PC = some (base + 62#64))
    (value : Address) (known : t.regs.get? .x12 = some value) :
    let after := writeAdvanced base destination_stepSite t .x12 (value + 1#64)
    ObservedReplay base (PeerSafe p base inputs output) t [siteAt destination_stepSite] [] after ∧ Frame p output s after := by
  refine ⟨?_, ((frame.prepared base destination_stepSite).put .x12 _ rfl).put .PC _ rfl⟩
  apply ObservedReplay.one _ (dataAccess_none t (show NoData (siteAt destination_stepSite) from trivial))
  apply frame.closedRegister call.boundary call.code call.loaded call.even destination_stepSite atPC .x12 _ (by decide)
  intro writes _ u _
  have valueReg : u.regs.get? .x12 = some value := by
    rw [prepared_regs_peers]
    exact prepared_read destination_stepSite .x12 value known (by decide)
  exact execute_addi u _ _ _ (1 : BitVec 12) value (read_argument u .x12 value valueReg)
    (write_argument u .x12 (value + (1 : BitVec 64)))

private def count_stepSite : Fin sites.length := ⟨21, by decide⟩

theorem loop_count_step {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (call : Invocation p s base inputs output)
    (frame : Frame p output s t) (atPC : t.regs.get? .PC = some (base + 64#64))
    (value : Address) (known : t.regs.get? .x15 = some value) :
    let after := writeAdvanced base count_stepSite t .x15 (value + (-1 : BitVec 64))
    ObservedReplay base (PeerSafe p base inputs output) t [siteAt count_stepSite] [] after ∧ Frame p output s after := by
  refine ⟨?_, ((frame.prepared base count_stepSite).put .x15 _ rfl).put .PC _ rfl⟩
  apply ObservedReplay.one _ (dataAccess_none t (show NoData (siteAt count_stepSite) from trivial))
  apply frame.closedRegister call.boundary call.code call.loaded call.even count_stepSite atPC .x15 _ (by decide)
  intro writes _ u _
  have valueReg : u.regs.get? .x15 = some value := by
    rw [prepared_regs_peers]
    exact prepared_read count_stepSite .x15 value known (by decide)
  exact execute_addi u _ _ _ (-1 : BitVec 12) value (read_argument u .x15 value valueReg)
    (write_argument u .x15 (value + (-1 : BitVec 64)))

private def branchSite : Fin sites.length := ⟨22, by decide⟩

def loopDest (base : Address) (count : BitVec 64) : Address :=
  if count = 0#64 then base + 68#64 else base + 52#64

theorem loop_branch {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (call : Invocation p s base inputs output)
    (frame : Frame p output s t) (atPC : t.regs.get? .PC = some (base + 66#64))
    (count : BitVec 64) (known : t.regs.get? .x15 = some count) :
    let u := prepared base branchSite t
    let changed := if count = 0#64 then u else put u .nextPC (base + 52#64)
    let after := put changed .PC (loopDest base count)
    ObservedReplay base (PeerSafe p base inputs output) t [siteAt branchSite] [] after ∧ Frame p output s after := by
  have fallthrough : sequentialTarget base branchSite = base + 68#64 := by
    change base + 66#64 + 2#64 = base + 68#64
    rw [BitVec.add_assoc]
    rfl
  have destination : base + 66#64 + sign_extend (m := 64) (-14 : BitVec 13) = base + 52#64 := by
    rw [BitVec.add_assoc]
    rfl
  have effect (writes : List (Address × BitVec 8)) (stable : Stable p s (prepared base branchSite (applyPeerWrites t writes))) :
      let u := prepared base branchSite (applyPeerWrites t writes)
      (execute_BTYPE (-14) (.Regidx 0) (.Regidx 15) .BNE).run u =
        .ok (.Retire_Success ()) (if ((count == (0 : Address)) == false) then put u .nextPC (base + 52#64) else u) := by
    dsimp only
    let u := prepared base branchSite (applyPeerWrites t writes)
    have pc : u.regs.get? .PC = some (base + 66#64) := by
      rw [prepared_regs_peers]
      exact prepared_read branchSite .PC _ atPC (by decide)
    have value : u.regs.get? .x15 = some count := by
      rw [prepared_regs_peers]
      exact prepared_read branchSite .x15 count known (by decide)
    exact execute_conditional u (-14) (.Regidx 15) (.Regidx 0) count 0 (base + 66#64) (base + 52#64) false
      (read_argument u .x15 count value) rfl pc destination (aligned_offset base call.even 52 (by decide))
      (call.boundary.profile u stable).1
  by_cases finish : count = 0#64
  · simp only [finish, if_true, loopDest]
    rw [← fallthrough]
    refine ⟨?_, (frame.prepared base branchSite).put .PC _ rfl⟩
    apply ObservedReplay.one _ (dataAccess_none t (show NoData (siteAt branchSite) from trivial))
    apply frame.closedFallthrough call.boundary call.code call.loaded call.even branchSite atPC
    intro writes _ _ stable
    have take : ((count == (0 : Address)) == false) = false := by rw [finish]; rfl
    simpa only [take, Bool.false_eq_true, if_false] using effect writes stable
  · simp only [finish, if_false, loopDest]
    refine ⟨?_, ((frame.prepared base branchSite).put .nextPC _ rfl).put .PC _ rfl⟩
    apply ObservedReplay.one _ (dataAccess_none t (show NoData (siteAt branchSite) from trivial))
    apply frame.closedBranch call.boundary call.code call.loaded call.even branchSite atPC (base + 52#64)
    intro writes _ _ stable
    have neq : count ≠ (0 : Address) := finish
    have take : ((count == (0 : Address)) == false) = true := by rw [beq_eq_false_iff_ne.mpr neq]; rfl
    simpa only [take, if_true] using effect writes stable


def copySites : List Site :=
  [siteAt loadSite, siteAt storeSite, siteAt source_stepSite, siteAt destination_stepSite,
    siteAt count_stepSite, siteAt branchSite]

private theorem read_after_write {s : Machine} (base : Address) (index : Fin sites.length)
    (r q : Register) (value : RegisterType q) (noPC : r ≠ .PC) (noNext : r ≠ .nextPC) (apart : r ≠ q) :
    (writeAdvanced base index s q value).regs.get? r = s.regs.get? r := by
  unfold writeAdvanced prepared
  rw [read_put_other _ _ _ _ noPC, read_put_other _ _ _ _ apart, read_put_other _ _ _ _ noNext]

private theorem read_stored {s : Machine} (base : Address) (index : Fin sites.length)
    (physical : Address) (byte : BitVec 8) (r : Register) (noPC : r ≠ .PC) (noNext : r ≠ .nextPC) :
    (put (Libp2p.VarintPut.RISCV64.patchByte (prepared base index s) physical byte) .PC
      (sequentialTarget base index)).regs.get? r = s.regs.get? r := by
  unfold prepared
  rw [read_put_other _ _ _ _ noPC]
  change (put s .nextPC (sequentialTarget base index)).regs.get? r = _
  exact read_put_other _ _ _ _ noNext

private theorem read_after_branch {s : Machine} (base : Address)
    (count : BitVec 64) (r : Register) (noPC : r ≠ .PC) (noNext : r ≠ .nextPC) :
    let u := prepared base branchSite s
    let changed := if count = 0#64 then u else put u .nextPC (base + 52#64)
    (put changed .PC (loopDest base count)).regs.get? r = s.regs.get? r := by
  dsimp only
  rw [read_put_other _ _ _ _ noPC]
  split
  · exact read_put_other _ _ _ _ noNext
  · rw [read_put_other _ _ _ _ noNext]
    exact read_put_other _ _ _ _ noNext

private theorem read_after_written {s : Machine} (base : Address) (index : Fin sites.length)
    (r : Register) (value : RegisterType r) (noPC : r ≠ .PC) :
    (writeAdvanced base index s r value).regs.get? r = some value := by
  unfold writeAdvanced
  rw [read_put_other _ _ _ _ noPC, read_put]

private theorem loop_ticks (base : Address) :
    sequentialTarget base loadSite = base + 56#64 ∧
    sequentialTarget base storeSite = base + 60#64 ∧
    sequentialTarget base source_stepSite = base + 62#64 ∧
    sequentialTarget base destination_stepSite = base + 64#64 ∧
    sequentialTarget base count_stepSite = base + 66#64 := by
  change base + 52#64 + 4#64 = _ ∧ base + 56#64 + 4#64 = _ ∧ base + 60#64 + 2#64 = _ ∧
    base + 62#64 + 2#64 = _ ∧ base + 64#64 + 2#64 = _
  simp only [BitVec.add_assoc, BitVec.reduceAdd, and_self]

set_option maxRecDepth 20000 in
private theorem copy_byte_prefix {p : Placement} {s t : Machine} {base source destination : Address}
    {inputs : List Region} {output : Region} (call : Invocation p s base inputs output)
    (frame : Frame p output s t) (atPC : t.regs.get? .PC = some (base + 52#64))
    (src : t.regs.get? .x13 = some source) (dst : t.regs.get? .x12 = some destination)
    (contained : ∃ r ∈ inputs, Span r source 1) (inside : output.Contains destination) :
    ∃ b, ObservedReplay base (PeerSafe p base inputs output) t [siteAt loadSite, siteAt storeSite] [⟨source, 1, false⟩, ⟨destination, 1, true⟩] b ∧ Frame p output s b ∧
      b.regs.get? .PC = some (base + 60#64) ∧
      b.regs.get? .x13 = some source ∧ b.regs.get? .x12 = some destination ∧
      b.mem = t.mem.insert (p.physical destination).toNat (mappedBytes (p.view s) source 1) ∧
      ∀ q, q ≠ .PC → q ≠ .nextPC → q ≠ .x14 → b.regs.get? q = t.regs.get? q := by
  obtain ⟨tick1, tick2, _, _, _⟩ := loop_ticks base
  let byte := mappedBytes (p.view s) source 1
  let a := writeAdvanced base loadSite t .x14 (byte.zeroExtend 64)
  have aProof := loop_load call frame atPC source src contained
  have apc : a.regs.get? .PC = some (base + 56#64) := by
    unfold a writeAdvanced
    rw [read_put, tick1]
  have aval : a.regs.get? .x14 = some (byte.zeroExtend 64) :=
    read_after_written base loadSite .x14 _ (by decide)
  have adst : a.regs.get? .x12 = some destination :=
    (read_after_write base loadSite .x12 .x14 _ (by decide) (by decide) (by decide)).trans dst
  let b := put (Libp2p.VarintPut.RISCV64.patchByte (prepared base storeSite a)
    (p.physical destination) ((byte.zeroExtend 64).truncate 8)) .PC (sequentialTarget base storeSite)
  have bProof := loop_store call aProof.2 apc destination adst _ aval inside
  have bpc : b.regs.get? .PC = some (base + 60#64) := by unfold b; rw [read_put, tick2]
  have bsrc : b.regs.get? .x13 = some source := by
    change (put (Libp2p.VarintPut.RISCV64.patchByte (prepared base storeSite a) _ _) .PC
      (sequentialTarget base storeSite)).regs.get? .x13 = _
    rw [read_stored _ _ _ _ _ (by decide) (by decide)]
    exact (read_after_write base loadSite .x13 .x14 _ (by decide) (by decide) (by decide)).trans src
  have bdst : b.regs.get? .x12 = some destination := by
    change (put (Libp2p.VarintPut.RISCV64.patchByte (prepared base storeSite a) _ _) .PC
      (sequentialTarget base storeSite)).regs.get? .x12 = _
    rw [read_stored _ _ _ _ _ (by decide) (by decide)]
    exact adst
  refine ⟨b, aProof.1.append bProof.1, bProof.2, bpc, bsrc, bdst, ?_, ?_⟩
  · have low : (byte.zeroExtend 64).truncate 8 = byte := by
      change (byte.setWidth 64).setWidth 8 = byte
      simp
    exact congrArg (fun v => t.mem.insert (p.physical destination).toNat v) low
  · intro r pc next tmp
    unfold b a
    rw [read_stored _ _ _ _ _ pc next, read_after_write _ _ _ _ _ pc next tmp]

set_option maxRecDepth 20000 in
private theorem copy_advance {p : Placement} {s t : Machine} {base source destination : Address}
    {inputs : List Region} {output : Region} (call : Invocation p s base inputs output)
    (frame : Frame p output s t) (atPC : t.regs.get? .PC = some (base + 60#64))
    (src : t.regs.get? .x13 = some source) (dst : t.regs.get? .x12 = some destination)
    (count : BitVec 64) (counter : t.regs.get? .x15 = some count) :
    ∃ e, ObservedReplay base (PeerSafe p base inputs output) t [siteAt source_stepSite, siteAt destination_stepSite, siteAt count_stepSite] [] e ∧
      Frame p output s e ∧ e.regs.get? .PC = some (base + 66#64) ∧
      e.regs.get? .x13 = some (source + 1#64) ∧ e.regs.get? .x12 = some (destination + 1#64) ∧
      e.regs.get? .x15 = some (count + (-1 : BitVec 64)) ∧ e.mem = t.mem ∧
      ∀ q, q ≠ .PC → q ≠ .nextPC → q ≠ .x13 → q ≠ .x12 → q ≠ .x15 → e.regs.get? q = t.regs.get? q := by
  obtain ⟨_, _, tick3, tick4, tick5⟩ := loop_ticks base
  let c := writeAdvanced base source_stepSite t .x13 (source + 1#64)
  have cProof := loop_source_step call frame atPC source src
  have cpc : c.regs.get? .PC = some (base + 62#64) := by
    unfold c writeAdvanced
    rw [read_put, tick3]
  have cdst : c.regs.get? .x12 = some destination :=
    (read_after_write base source_stepSite .x12 .x13 _ (by decide) (by decide) (by decide)).trans dst
  let d := writeAdvanced base destination_stepSite c .x12 (destination + 1#64)
  have dProof := loop_destination_step call cProof.2 cpc destination cdst
  have dpc : d.regs.get? .PC = some (base + 64#64) := by
    unfold d writeAdvanced
    rw [read_put, tick4]
  have dn : d.regs.get? .x15 = some count := by
    unfold d c
    rw [read_after_write _ _ _ _ _ (by decide) (by decide) (by decide),
      read_after_write _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact counter
  let remaining := count + (-1 : BitVec 64)
  let e := writeAdvanced base count_stepSite d .x15 remaining
  have eProof := loop_count_step call dProof.2 dpc count dn
  have epc : e.regs.get? .PC = some (base + 66#64) := by
    unfold e writeAdvanced
    rw [read_put, tick5]
  have en : e.regs.get? .x15 = some remaining := read_after_written base count_stepSite .x15 _ (by decide)
  refine ⟨e, cProof.1.append (dProof.1.append eProof.1), eProof.2, epc, ?_, ?_, en, rfl, ?_⟩
  · unfold e d
    rw [read_after_write _ _ _ _ _ (by decide) (by decide) (by decide),
      read_after_write _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact read_after_written base source_stepSite .x13 _ (by decide)
  · unfold e
    rw [read_after_write _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact read_after_written base destination_stepSite .x12 _ (by decide)
  · intro r pc next h13 h12 h15
    unfold e d c
    rw [read_after_write _ _ _ _ _ pc next h15,
      read_after_write _ _ _ _ _ pc next h12,
      read_after_write _ _ _ _ _ pc next h13]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 20000 in
theorem copy_iteration {p : Placement} {s t : Machine} {base source destination : Address}
    {inputs : List Region} {output : Region} (call : Invocation p s base inputs output)
    (frame : Frame p output s t) (atPC : t.regs.get? .PC = some (base + 52#64))
    (src : t.regs.get? .x13 = some source) (dst : t.regs.get? .x12 = some destination)
    (count : BitVec 64) (counter : t.regs.get? .x15 = some count)
    (contained : ∃ r ∈ inputs, Span r source 1) (inside : output.Contains destination) :
    ∃ final, ObservedReplay base (PeerSafe p base inputs output) t copySites [⟨source, 1, false⟩, ⟨destination, 1, true⟩] final ∧ Frame p output s final ∧
      final.regs.get? .PC = some (loopDest base (count + (-1 : BitVec 64))) ∧
      final.regs.get? .x13 = some (source + 1#64) ∧ final.regs.get? .x12 = some (destination + 1#64) ∧
      final.regs.get? .x15 = some (count + (-1 : BitVec 64)) ∧
      final.mem = t.mem.insert (p.physical destination).toNat (mappedBytes (p.view s) source 1) ∧
      final.regs.get? .x10 = t.regs.get? .x10 ∧ final.regs.get? .x11 = t.regs.get? .x11 ∧
      final.regs.get? .x17 = t.regs.get? .x17 := by
  obtain ⟨m, first, mf, mpc, msrc, mdst, mmem, mregs⟩ :=
    copy_byte_prefix call frame atPC src dst contained inside
  have mn : m.regs.get? .x15 = some count := (mregs .x15 (by decide) (by decide) (by decide)).trans counter
  obtain ⟨e, middle, ef, epc, esrc, edst, en, emem, eregs⟩ := copy_advance call mf mpc msrc mdst count mn
  let remaining := count + (-1 : BitVec 64)
  let chosen := if remaining = 0#64 then prepared base branchSite e
    else put (prepared base branchSite e) .nextPC (base + 52#64)
  let final := put chosen .PC (loopDest base remaining)
  have last := loop_branch call ef epc remaining en
  have ends : ObservedReplay base (PeerSafe p base inputs output) t copySites [⟨source, 1, false⟩, ⟨destination, 1, true⟩] final := by
    simpa only [List.append_nil] using first.append (middle.append last.1)
  refine ⟨final, ends, last.2, read_put _ _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (read_after_branch _ _ _ (by decide) (by decide)).trans esrc
  · exact (read_after_branch _ _ _ (by decide) (by decide)).trans edst
  · exact (read_after_branch _ _ _ (by decide) (by decide)).trans en
  · have untouched : final.mem = e.mem := by
      unfold final chosen
      split <;> rfl
    exact untouched.trans (emem.trans mmem)
  all_goals
    rw [show final.regs.get? _ = e.regs.get? _ from read_after_branch _ _ _ (by decide) (by decide),
      eregs _ (by decide) (by decide) (by decide) (by decide) (by decide),
      mregs _ (by decide) (by decide) (by decide)]

def copyMemory (p : Placement) (s : Machine) (source destination : Address) : Nat → Machine → Machine
  | 0, t => t
  | n + 1, t =>
    let patched := Libp2p.VarintPut.RISCV64.patchByte t (p.physical destination)
      (mappedBytes (p.view s) source 1)
    copyMemory p s (source + 1#64) (destination + 1#64) n patched

def copyData (p : Placement) (s : Machine) (source destination : Address) (count : Nat) (t : Machine) :=
  (copyMemory p s source destination count t).mem

theorem copyData_eq (p : Placement) (s : Machine) (source destination : Address) (n : Nat)
    (t u : Machine) (same : t.mem = u.mem) :
    copyData p s source destination n t = copyData p s source destination n u := by
  induction n generalizing source destination t u with
  | zero => exact same
  | succ n ih =>
    unfold copyData copyMemory
    apply ih
    change t.mem.insert _ _ = u.mem.insert _ _
    rw [same]

def copyAccesses (source destination : Address) : Nat → List DataAccess
  | 0 => []
  | n + 1 => ⟨source, 1, false⟩ :: ⟨destination, 1, true⟩ ::
    copyAccesses (source + 1#64) (destination + 1#64) n

theorem copy_loop {p : Placement} {s t : Machine} {base source destination : Address}
    {inputs : List Region} {output : Region} (call : Invocation p s base inputs output)
    (frame : Frame p output s t) (atPC : t.regs.get? .PC = some (base + 52#64))
    (src : t.regs.get? .x13 = some source) (dst : t.regs.get? .x12 = some destination)
    (n : Nat) (bounded : n < 16) (ctr : t.regs.get? .x15 = some (BitVec.ofNat 64 (n+1)))
    (inputsReady : ∀ i < n+1, ∃ r ∈ inputs, Span r (source + BitVec.ofNat 64 i) 1)
    (outputReady : ∀ i < n+1, output.Contains (destination + BitVec.ofNat 64 i)) :
    ∃ final steps, ObservedReplay base (PeerSafe p base inputs output) t steps (copyAccesses source destination (n+1)) final ∧ steps.length = 6 * (n+1) ∧
      steps = (List.replicate (n+1) copySites).flatten ∧
      Frame p output s final ∧ final.regs.get? .PC = some (base + 68#64) ∧
      final.regs.get? .x13 = some (source + BitVec.ofNat 64 (n+1)) ∧
      final.regs.get? .x12 = some (destination + BitVec.ofNat 64 (n+1)) ∧
      final.regs.get? .x15 = some 0 ∧
      final.mem = copyData p s source destination (n+1) t ∧
      final.regs.get? .x10 = t.regs.get? .x10 ∧ final.regs.get? .x11 = t.regs.get? .x11 ∧
      final.regs.get? .x17 = t.regs.get? .x17 := by
  induction n generalizing t source destination with
  | zero =>
    obtain ⟨u, run, uf, pc, usrc, udst, un, umem, x10, x11, x17⟩ :=
      copy_iteration call frame atPC src dst (BitVec.ofNat 64 (0+1)) ctr
        (by simpa using inputsReady 0 (by decide)) (by simpa using outputReady 0 (by decide))
    have pc' : u.regs.get? .PC = some (base + 68#64) := by simpa [loopDest] using pc
    exact ⟨u, copySites, run, rfl, rfl, uf, pc', usrc, udst, un, umem, x10, x11, x17⟩
  | succ n ih =>
    obtain ⟨u, run, uf, pc, usrc, udst, un, umem, x10, x11, x17⟩ :=
      copy_iteration call frame atPC src dst (BitVec.ofNat 64 (n+1+1)) ctr
        (by simpa using inputsReady 0 (by omega)) (by simpa using outputReady 0 (by omega))
    have counterStep : BitVec.ofNat 64 (n+1+1) + (-1 : BitVec 64) = BitVec.ofNat 64 (n+1) := by
      rw [BitVec.ofNat_add, BitVec.add_assoc, show 1#64 + (-1 : BitVec 64) = 0#64 from rfl, BitVec.add_zero]
    rw [counterStep] at pc un
    have nonzero : BitVec.ofNat 64 (n+1) ≠ 0#64 := by
      intro eq
      have natEq := congrArg BitVec.toNat eq
      change (n+1) % 2^64 = 0 at natEq
      rw [Nat.mod_eq_of_lt (by omega)] at natEq
      omega
    have pc' : u.regs.get? .PC = some (base + 52#64) := by simpa [loopDest, nonzero] using pc
    have nextSource (a : Address) (i : Nat) : a + 1#64 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i+1) := by
      rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add, Nat.add_comm]
    obtain ⟨final, steps, loop, bound, exactSites, ff, fpc, isrc, idst, zero, fmem, f10, f11, f17⟩ :=
      ih uf pc' usrc udst (by omega) un
        (fun i hi => by rw [nextSource]; exact inputsReady _ (by omega))
        (fun i hi => by rw [nextSource]; exact outputReady _ (by omega))
    refine ⟨final, copySites ++ steps, run.append loop, ?_, ?_, ff, fpc, ?_, ?_, zero, ?_,
      f10.trans x10, f11.trans x11, f17.trans x17⟩
    · rw [List.length_append, bound, show copySites.length = 6 from rfl]
      omega
    · rw [exactSites]
      rfl
    · simpa only [nextSource] using isrc
    · simpa only [nextSource] using idst
    · unfold copyData copyMemory
      exact fmem.trans (copyData_eq p s _ _ (n+1) u _ umem)

#print axioms copy_loop

#print axioms copy_iteration

#print axioms loop_branch

#print axioms loop_load
#print axioms loop_store

end Libp2p.Observed.RISCV64
