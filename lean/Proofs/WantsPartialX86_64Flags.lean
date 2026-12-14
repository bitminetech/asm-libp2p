import Proofs.WantsPartialX86_64Prefix
import Proofs.SendsPartialInput

namespace Libp2p.WantsPartial.X86_64

open Libp2p.SendsPartial (View view_of_reads)

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree)
open VarintPut.X86_64 (Region)

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

structure FlagsReady (base : Addr) (s t : Cpu) : Prop where
  pc : t.rip = flagsEntry base
  running : t.ms = none
  sp : t.regs.rsp = slot s 0
  state : t.regs.rdi = stateAddr s
  query : t.regs.rsi = queryAddr s
  output : t.regs.rdx = slot s 4
  memory : t.mem = prefixMemory base s

theorem startsFlags {rights : Rights} {base : Addr} {s : Cpu} (e : Entry rights base s) :
    ∃ t, Retires rights base ((List.range 6).map (wrapperAccess base s)) s t ∧ FlagsReady base s t := by
  obtain ⟨t, run, pc, live, sp, state, query, out, memory⟩ := prefix_run e
  exact ⟨t, run, pc, live, sp, state, query, out, memory⟩

theorem slot_nat {rights : Rights} {base : Addr} {s : Cpu} (e : Entry rights base s) (i : Fin 7) :
    (slot s i.val).toNat = s.regs.rsp.toNat - 48 + 8 * i.val := by
  have sp := e.stackExtent.1
  have extent := e.stackExtent.2
  have hi := i.isLt
  have v : (48#64 : Addr).toNat ≤ s.regs.rsp.toNat := sp
  have word := BitVec.toNat_sub_of_le v
  change (s.regs.rsp - 48#64 + BitVec.ofNat 64 (8 * i.val)).toNat = _
  rw [BitVec.toNat_add, word]
  change (s.regs.rsp.toNat - 48 + (BitVec.ofNat 64 (8 * i.val)).toNat) % 2^64 = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * i.val < 2^64)]
  exact Nat.mod_eq_of_lt (by change s.regs.rsp.toNat - 48 + 8 * i.val < 2^64; omega)

theorem slot_align {rights : Rights} {base : Addr} {s : Cpu} (e : Entry rights base s) (i : Fin 7) :
    (slot s i.val).toNat % 8 = 0 := by
  rw [slot_nat e i]
  have := e.stackAligned
  have := e.stackExtent.1
  omega

theorem slot_extent {rights : Rights} {base : Addr} {s : Cpu} (e : Entry rights base s) (i : Fin 7) :
    (slot s i.val).toNat + 8 ≤ 2^64 := by
  rw [slot_nat e i]
  have := e.stackExtent.1
  have := e.stackExtent.2
  have := i.isLt
  omega

theorem slot_disjoint {s : Cpu} (i j : Fin 7) (different : i ≠ j) :
    Disjoint (slot s i.val) 8 (slot s j.val) 8 := by
  rintro a ⟨u, within, here⟩ ⟨v, bound, there⟩
  have same := here.symm.trans there
  unfold slot at same
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add] at same
  have eq := congrArg BitVec.toNat ((BitVec.add_right_inj (frame s)).mp same)
  have hi := i.isLt
  have hj := j.isLt
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * i.val + u < 2^64),
    Nat.mod_eq_of_lt (by omega : 8 * j.val + v < 2^64)] at eq
  exact different (Fin.eq_of_val_eq (by omega))

theorem read_subspan {m n : Mem} {p : Addr} {extent off : Nat}
    (agreement : Agree m n p extent) (fits : off + 8 ≤ extent) :
    m.readSize .q (PartialFlags.offset p off) = n.readSize .q (PartialFlags.offset p off) :=
  (show Agree m n (PartialFlags.offset p off) 8 from fun a h => agreement a (subspan fits h)).readWord

private theorem flagsGeometry {rights : Rights} {base : Addr} {s : Cpu} (e : Entry rights base s) :
    (flagsInput s).Geometry (input s).bytes := by
  have h := e.layout.partialFlags
  exact ⟨h.stateAligned, h.queryAligned, slot_align e 4, h.stateSpan, h.querySpan, slot_extent e 4,
    h.header, h.activePeer, h.activeTopic, h.activeTables⟩

theorem flagsView {rights : Rights} {base : Addr} {s t : Cpu} (e : Entry rights base s)
    (ready : FlagsReady base s t) : View (flagsInput s) (PartialFlags.X86_64.input t) := by
  apply view_of_reads (j := PartialFlags.X86_64.input t) (flagsGeometry e) e.layout.topicIndex ready.state.symm ready.query.symm ready.output.symm
  · intro off fits
    rw [PartialFlags.X86_64.input, ready.memory]
    exact (read_subspan (prefix_agree base s e.stateFrame) fits).symm
  · intro off fits
    rw [PartialFlags.X86_64.input, ready.memory]
    exact (read_subspan (prefix_agree base s e.queryFrame) fits).symm

private theorem flags_code {rights : Rights} {base : Addr} {s t : Cpu} (entry : Entry rights base s)
    (ready : FlagsReady base s t) : PartialFlags.X86_64.ImageLoaded (flagsEntry base) t.mem := by
  rw [ready.memory]
  have same := prefix_agree base s (fun a pc stack => entry.frameFlags a stack pc)
  unfold PartialFlags.X86_64.ImageLoaded PartialFlags.X86_64.memoryImage at *
  refine Eq.trans ?_ entry.flagsImage
  apply List.map_congr_left
  intro i inside
  rw [same _ ⟨i, List.mem_range.mp inside, rfl⟩]

theorem prefix_return (base : Addr) (s : Cpu) :
    (prefixMemory base s).readSize .q (slot s 0) = flagsResume base := by
  unfold prefixMemory
  exact readSize_writeSize_q _ _ _

private theorem flagsReturn_apart (base : Addr) :
    ∀ off ∈ PartialFlags.X86_64.offsets,
      flagsEntry base + BitVec.ofNat 64 off ≠ flagsResume base := by
  intro off h hit
  have bound : ∀ off ∈ PartialFlags.X86_64.offsets, off < 96 := by decide +kernel
  have fits := bound off h
  change base - 96#64 + BitVec.ofNat 64 off = base + 28#64 at hit
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc] at hit
  have initial := (BitVec.add_right_inj base).mp hit
  have moved := congrArg (fun v => 96#64 + v) initial
  change 96#64 + (-96#64 + BitVec.ofNat 64 off) = 124#64 at moved
  rw [← BitVec.add_assoc, show 96#64 + (-96#64) = 0#64 by rfl, BitVec.zero_add] at moved
  have n := congrArg BitVec.toNat moved
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2^64)] at n
  change off = 124 at n
  omega

theorem flagsBoundary {rights : Rights} {base : Addr} {s t : Cpu} (e : Entry rights base s)
    (ready : FlagsReady base s t) : PartialFlags.X86_64.Boundary rights (flagsEntry base) t (input s).bytes := by
  let v := flagsView e ready
  let f := flagsInput s
  have geometry := v.geometry (flagsGeometry e) e.layout.topicIndex
  have readState (n : Nat) (h : n + 8 ≤ (input s).bytes) :
      rights.read (PartialFlags.offset f.state n) 8 := e.stateReadable n 8 h
  have readQuery (n : Nat) (h : n + 8 ≤ 16) :
      rights.read (PartialFlags.offset f.query n) 8 := e.queryReadable n 8 h
  have head (n : Nat) (h : n + 8 ≤ 1368) : n + 8 ≤ (input s).bytes :=
    Nat.le_trans h e.layout.partialFlags.header
  have word : t.mem.readSize .q t.regs.rsp = flagsResume base := by
    rw [ready.memory, ready.sp]
    exact prefix_return base s
  have aligned : t.regs.rsp.toNat % 16 = 8 := by
    rw [ready.sp]
    change (slot s (0 : Fin 7).val).toNat % 16 = 8
    rw [slot_nat e 0]
    change (s.regs.rsp.toNat - 48) % 16 = 8
    have := e.stackExtent.1
    have := e.stackAligned
    omega
  refine ⟨geometry, flags_code e ready, ready.pc, ready.running, ?_, e.flagsCanonical.2,
    e.flagsExtent, ready.sp ▸ slot_extent e 0, aligned, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ready.sp ▸ e.stackReadable 0, v.output ▸ e.stackWritable 4, word ▸ e.resumeCanonical.1,
    ?_, ?_⟩
  · intro i j
    have bounds : ∀ i : Fin 20, PartialFlags.X86_64.offsets[i.val]! +
       PartialFlags.X86_64.instructions[i.val]!.len ≤ PartialFlags.X86_64.image.length := by decide +kernel
    apply e.executable
    exact .inr (.inl ⟨PartialFlags.X86_64.offsets[i.val]! + j.val, by have := bounds i; have := j.isLt; omega,
      by rw [BitVec.ofNat_add, BitVec.add_assoc]⟩)
  · rw [← v.state]
    exact readState _ (head _ (by decide))
  · intro _
    rw [← v.query]
    have h := readQuery 0 (by decide)
    change rights.read (f.query + 0#64) 8 at h
    rwa [BitVec.add_zero] at h
  · intro _
    rw [← v.state]
    exact readState _ (head _ (by decide))
  · intro on
    rw [← v.capabilityAddr]
    have active : f.enabled ≠ 0#64 := fun no => on (v.enabled.symm.trans no)
    change rights.read (PartialFlags.offset f.state (f.peerTable.toNat + f.peer.toNat * PartialFlags.peerRecordBytes + PartialFlags.peerFlagsOffset)) 8
    exact readState _ (PartialFlags.peer_read_fits (e.layout.partialFlags.activeTables active)
      (e.layout.partialFlags.activePeer active))
  · intro _ _
    rw [← v.state]
    exact readState _ (head _ (by decide))
  · intro _ _
    rw [← v.query]
    exact readQuery 8 (by decide)
  · intro _ _
    rw [← v.state]
    exact readState _ (head _ (by decide))
  · intro on _
    rw [← v.subscriptionAddr]
    have active : f.enabled ≠ 0#64 := fun no => on (v.enabled.symm.trans no)
    change rights.read (PartialFlags.offset f.state (f.subscriptionTable.toNat + (f.peer.toNat * f.topicCount.toNat + f.topic.toNat) * PartialFlags.subscriptionRecordBytes)) 8
    exact readState _ (PartialFlags.subscription_read_fits (e.layout.partialFlags.activeTables active)
      (e.layout.partialFlags.activePeer active) e.layout.topicIndex)
  · rw [word]
    exact flagsReturn_apart base
  · rw [ready.output, ready.state, ready.query, ready.sp]
    rintro a ⟨i, hi, h⟩
    have out : Span (slot s 4) 8 a := ⟨i, hi, h⟩
    have stack := slot_frame s 4 (by decide) out
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨j, hj, h⟩
      exact e.frameFlags a stack ⟨j, hj, h⟩
    · rintro ⟨j, hj, h⟩
      exact e.stateFrame a ⟨j, hj, h⟩ stack
    · rintro ⟨j, hj, h⟩
      exact e.queryFrame a ⟨j, hj, h⟩ stack
    · rintro ⟨j, hj, h⟩
      exact slot_disjoint (i := 4) (j := 0) (by decide) a out ⟨j, hj, h⟩

def flagsMemory (base : Addr) (s : Cpu) : Mem :=
  (prefixMemory base s).writeSize .q (slot s 4) (flagsInput s).result

theorem flagsTrace {rights : Rights} {base : Addr} {s t : Cpu} (e : Entry rights base s)
    (ready : FlagsReady base s t) :
    PartialFlags.X86_64.events (flagsEntry base) t =
      PartialFlags.X86_64.trace (flagsEntry base) (slot s 0) (flagsInput s) := by
  have v := flagsView e ready
  have paths : PartialFlags.X86_64.path (PartialFlags.X86_64.input t) =
      PartialFlags.X86_64.path (flagsInput s) := by
    unfold PartialFlags.X86_64.path
    rw [← v.enabled]
    by_cases off : (flagsInput s).enabled = 0#64
    · rw [if_pos off, if_pos off]
    · rw [if_neg off, if_neg off, ← v.capability off]
  unfold PartialFlags.X86_64.events PartialFlags.X86_64.trace
  rw [paths, ready.sp]
  apply List.map_congr_left
  intro i _
  simp only [PartialFlags.X86_64.projected, ← v.state, ← v.query, ← v.output,
    ← v.capabilityAddr, ← v.subscriptionAddr]

theorem returnsFlags {rights : Rights} {base : Addr} {s t : Cpu} (e : Entry rights base s)
    (ready : FlagsReady base s t) :
    ∃ u, Retires rights base
      ((PartialFlags.X86_64.trace (flagsEntry base) (slot s 0) (flagsInput s)).map flagsAccess) t u ∧
      u.rip = flagsResume base ∧ u.ms = none ∧ u.regs.rsp = localStack s ∧
      u.mem = flagsMemory base s ∧ PartialFlags.X86_64.Preserved t u := by
  obtain ⟨u, retired, live, rip, sp, kept, effect⟩ := callFlags (flagsBoundary e ready)
  rw [flagsTrace e ready] at retired
  refine ⟨u, retired, ?_, live, ?_, ?_, kept⟩
  · rw [rip, ready.memory, ready.sp, prefix_return]
  · rw [sp, ready.sp, ← nested_slot]
    exact BitVec.sub_add_cancel (localStack s) 8#64
  · rw [effect, ready.memory, ready.output, PartialFlags.X86_64.answer, ← (flagsView e ready).result]
    rfl

end Libp2p.WantsPartial.X86_64
