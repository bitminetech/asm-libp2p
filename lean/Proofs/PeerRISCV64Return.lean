import Proofs.PeerRISCV64Select

noncomputable section
namespace Libp2p.Peer.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open ConnHandle.RISCV64 (read_x5 read_x10 write_x5)
open MplexHeader.RISCV64 (Outside mapped_saved_word mapped_outside_word)
open VarintLength.RISCV64 (patchWord region_contains_offset patchWord_commute_peers
  applyPeerWrites applyPeerWrites_regs put_peers)
open ShellPollSet.RISCV64 (patchWord_outside)

variable [placement : Placement]

set_option linter.unusedSimpArgs false in
omit placement in
private theorem output_vmem_from_RAM {s : Machine} {address physical word : Address}
    (ram : Libp2p.VarintLength.RISCV64.OrdinaryWordWrite s address physical) (aligned : address.toNat % 8 = 0)
    (pointer : s.regs.get? .x5 = some address) :
    (vmem_write (.Regidx 5#5) 0#64 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) (Libp2p.VarintLength.RISCV64.patchWord s physical word) := by
  have read : (rX_bits (.Regidx 5#5)).run s = .ok address s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x5 address pointer]
  have unmasked := ram.unmasked
  have writes := Libp2p.VarintLength.RISCV64.virtualWordWrite ram aligned word
  simp only [EStateM.run] at read unmasked writes
  simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, read, unmasked, writes,
    SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
    ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]

omit placement in
private theorem execute_store (s after : Machine) (word : BitVec 64)
    (known : s.regs.get? .x10 = some word)
    (write : (vmem_write (.Regidx 5) 0#64 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) after) :
    (execute_STORE 0 (.Regidx 10) (.Regidx 5) 8).run s =
      .ok (.Retire_Success ()) after := by
  have read : (rX_bits (.Regidx 10)).run s = .ok word s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x10 word known]
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb word ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = word := by
    change (word.extractLsb' 0 64).setWidth 64 = word
    rw [BitVec.setWidth_eq, BitVec.extractLsb'_eq_self]
  simp only [execute_STORE, run_bind, run_pure, width, read]
  erw [low, write]
  rfl

theorem output_span {c : Call} {p : Mapping} {s : Machine} (b : Boundary c p s) :
    Span c.out c.output 8 :=
  fun _ hi => region_contains_offset _ b.outValid _ hi

theorem Boundary.outputLoaded {c : Call} {p : Mapping} {s t : Machine} (b : Boundary c p s)
    (old : Loaded c p t) (value : Address) :
    Loaded c p (patchWord t (p.physical c.output) value) := by
  have unchanged (text : Region) (apart : MplexHeader.RISCV64.physicalApart p c.out text)
      (address : Address) (inside : text.Contains address) :
      (p.view (patchWord t (p.physical c.output) value)).byteAt address = (p.view t).byteAt address := by
    change ((patchWord t (p.physical c.output) value).mem[(p.physical address).toNat]?).getD 0 =
      (t.mem[(p.physical address).toNat]?).getD 0
    rw [patchWord_outside]
    intro j hj eq
    apply apart _ (output_span b j hj) address inside
    rw [b.contiguous c.output (.inr rfl) j hj]
    exact eq.symm
  constructor
  · intro i hi
    rw [unchanged c.text b.outputText _ (region_contains_offset _ b.textValid i (by
      rw [image_length] at hi; change i < 72; omega))]
    exact old.wrapper i hi
  · intro i hi
    have length : Slot.RISCV64.image.length ≤ Slot.RISCV64.executableExtent := by decide +kernel
    have member : c.leafText.Contains (c.leafPC + BitVec.ofNat 64 i) :=
      region_contains_offset _ b.leafTextValid i (by change i < Slot.RISCV64.executableExtent; omega)
    rw [unchanged c.leafText b.outputLeaf (c.leafPC + BitVec.ofNat 64 i) member]
    exact old.leaf i hi

theorem Active.outputStore {c : Call} {p : Mapping} {s t : Machine}
    (b : Boundary c p s) (a : Active c p s t 23) (value : Address)
    (ptr : t.regs.get? .x5 = some c.output) (reg : t.regs.get? .x10 = some value) :
    let u := storeAdvanced p c.base 23 t c.output value
    ClosedStep c p 23 t u ∧ Active c p s u 24 ∧ Outside p t u [c.frame,c.out] := by
  let u := storeAdvanced p c.base 23 t c.output value
  have pre := a.stable.put .nextPC (sequential c.base 23) rfl
  have stable := (pre.patch _ value (b.ordinary c.output (.inr rfl))).put .PC (sequential c.base 23) rfl
  have loaded := (b.outputLoaded a.loaded value).memory (t := u) rfl
  have pc : u.regs.get? .PC = some (sitePC c.base 24) :=
    (read_put _ _ _).trans (congrArg some (pc_next _ 23 24 rfl))
  have stack : u.regs.get? .x2 = some c.descriptor :=
    (store_other p c.base 23 t c.output value .x2 (by decide) (by decide)).trans a.stack
  refine ⟨⟨?_, ?_⟩, ⟨stable, loaded, pc, stack⟩, ?_⟩
  · simp only [observed, wrapperEvent, ptr, Option.map_some]
  · intro writes safe
    obtain ⟨st, _, ready⟩ := b.peerReady a.stable a.loaded 23 a.pc writes safe
    let m := prepare c.base 23 (applyPeerWrites t writes)
    have mregs (r : Register) (apart : r ≠ .nextPC) : m.regs.get? r = t.regs.get? r := by
      rw [show m = prepare c.base 23 (applyPeerWrites t writes) from rfl,
        prepare_read apart, applyPeerWrites_regs]
    have ram := b.write m (st.put .nextPC (sequential c.base 23) rfl) c.output (.inr rfl)
    have w := output_vmem_from_RAM (word := value) ram b.outputAligned ((mregs .x5 (by decide)).trans ptr)
    have effect := execute_store _ _ value ((mregs .x10 (by decide)).trans reg) w
    have ran := ready.retire effect (sequential c.base 23) (read_put _ _ _)
    have commute : storeAdvanced p c.base 23 (applyPeerWrites t writes) c.output value =
        applyPeerWrites u writes := by
      simp only [u, storeAdvanced, prepare_peers]
      rw [patchWord_commute_peers]
      · exact put_peers _ _ _ _
      · intro k hk j hj
        rw [← b.contiguous c.output (.inr rfl) j hj]
        exact ((safe k hk).2 c.out (by simp [Call.loans]) _ (output_span b j hj)).symm
    rw [← commute]
    exact ran
  · intro addr outside
    change (patchWord t (p.physical c.output) value).mem[addr.toNat]? = _
    apply patchWord_outside
    intro j hj eq
    apply outside c.out (by simp)
    exact ⟨c.output + BitVec.ofNat 64 j, output_span b j hj, (b.contiguous _ (.inr rfl) j hj).trans eq.symm⟩

omit placement in
theorem high32_bytes (m : LinuxMapping) (a : Address) :
    mappedBytes m (a + 4#64) 4 = (mappedBytes m a 8).extractLsb' 32 32 := by
  simp only [mappedBytes, BitVec.add_assoc, BitVec.reduceAdd]
  rw [BitVec.extractLsb'_append_eq_of_le (by decide : 8 ≤ 32),
    BitVec.extractLsb'_append_eq_of_le (by decide : 8 ≤ 24),
    BitVec.extractLsb'_append_eq_of_le (by decide : 8 ≤ 16),
    BitVec.extractLsb'_append_eq_left]

omit placement in
private theorem one_equivalent (w : BitVec 32) :
    w.signExtend 64 = 1#64 ↔ w.toNat = 1 := by
  constructor
  · intro eq
    have value := congrArg BitVec.toNat eq
    rw [BitVec.toNat_signExtend, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (show w.toNat < 2 ^ 64 from Nat.lt_trans w.isLt (by decide))] at value
    change w.toNat + (if w.msb then 2 ^ 64 - 2 ^ 32 else 0) = 1 at value
    cases msb : w.msb <;> simp [msb] at value <;> omega
  · intro eq
    have word : w = 1#32 := BitVec.eq_of_toNat_eq eq
    rw [word]
    decide

theorem selected_reference {c : Call} {p : Mapping} {s : Machine}
    (b : Boundary c p s) :
    (if c.raw = 0 then 0 else if gateWord c p s = 1#64 then c.raw else 0) = result c p s := by
  unfold result
  rw [checked_result_word b.geometry]
  change _ = if rawResult c p s = 0 then _ else _
  rw [← b.initialRaw]
  by_cases absent : c.raw = 0
  · simp [absent]
  · rw [if_neg absent, if_neg absent]
    unfold gateWord
    rw [show c.gateAddress = (c.node + BitVec.ofNat 64 c.raw.toNat) + 4#64 by simp,
      high32_bytes]
    simp only [one_equivalent]
    have live (w : BitVec 64) : (w.extractLsb' 32 32).toNat = Slot.Header.live w := by
      rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
      unfold Slot.Header.live
      have bound := w.isLt
      exact Nat.mod_eq_of_lt (by omega)
    simp only [live]
    have raw : BitVec.ofNat 64 (Slot.lookup (slotTable c.geometry)
        (fun offset => mappedBytes (p.view s) (c.node + BitVec.ofNat 64 offset) 8)
        (c.initialWord p s)) = c.raw := b.initialRaw.symm
    rw [raw]
    rfl

theorem suffix {c : Call} {p : Mapping} {s t : Machine}
    (b : Boundary c p s) (active : Active c p s t 14)
    (saved : mappedBytes (p.view t) c.returnSlot 8 = c.caller)
    (node : mappedBytes (p.view t) (c.slot 3) 8 = c.node)
    (output : mappedBytes (p.view t) (c.slot 4) 8 = c.output)
    (temp : mappedBytes (p.view t) c.temporary 8 = c.raw)
    (outside : Outside p s t [c.frame,c.out]) :
    ∃ final, Prefix c p (gateSites c p s ++ [22,23,24,25,26,27]) t final ∧ Stable p s final ∧
      final.regs.get? .PC = some c.caller ∧ final.regs.get? .x1 = some c.caller ∧
      final.regs.get? .x2 = some c.stack ∧ final.regs.get? .x10 = some 0#64 ∧
      mappedBytes (p.view final) c.output 8 = result c p s ∧ Outside p s final [c.frame,c.out] := by
  obtain ⟨d, gate, dActive, dMem, selected⟩ := gate_prefix b active temp node outside
  rw [selected_reference b] at selected
  let value := result c p s
  let e := advanceRegister c.base 22 d .x5 c.output
  have eMem : e.mem = t.mem := dMem
  have outD : mappedBytes (p.view d) (c.slot 4) 8 = c.output := by
    simpa only [Placement.view, dMem] using output
  obtain ⟨dst, eActive⟩ := dActive.cachedWord b 4 (r 5) .x5 id 32 c.output rfl outD rfl
    write_x5 (by decide) (by decide) rfl
    (by simp only [observed, wrapperEvent, dActive.stack, Option.map_some]) (j := 23) rfl
  let f := storeAdvanced p c.base 23 e c.output value
  have eValue : e.regs.get? .x10 = some value :=
    (advance_other _ 22 d .x5 .x10 c.output (by decide) (by decide) (by decide)).trans selected
  obtain ⟨store, fActive, fOutside⟩ := eActive.outputStore b value
    (advance_known _ 22 d .x5 c.output (by decide)) eValue
  let g := advanceRegister c.base 24 f .x10 0#64
  obtain ⟨zero, gActive⟩ := fActive.const b .x10 0#64 (r 10) 0 rfl
    (fun _ => rfl) (by decide) (by decide) rfl rfl (j := 25) rfl
  have gZero := advance_known c.base 24 f .x10 0#64 (by decide)
  have keepLink : mappedBytes (p.view g) c.returnSlot 8 = c.caller := by
    have keep := mapped_outside_word p e (p.physical c.output) value c.returnSlot (fun i hi j hj => by
      rw [← b.contiguous _ (.inr rfl) j hj]
      exact b.frameOutput _ (b.frameSpan (c.slotWord 7) i hi) _ (output_span b j hj))
    have same : p.view e = p.view t := by simp only [Placement.view, eMem]
    rw [same, saved] at keep
    exact keep
  obtain ⟨final, finish, stable, pc, link, stack, status, memory⟩ := epilogue b gActive keepLink gZero
  refine ⟨final, gate.append (.cons dst (.cons store (.cons zero finish))), stable, pc, link,
    stack, status, ?_, (outside.trans (Outside.same eMem)).trans
      (fOutside.trans (Outside.same memory))⟩
  have same : p.view final = p.view (patchWord e (p.physical c.output) value) := by
    simp only [Placement.view, memory]
    rfl
  rw [same]
  exact mapped_saved_word p e c.output value (b.contiguous _ (.inr rfl))

theorem serial {c : Call} {p : Mapping} {s : Machine} (b : Boundary c p s) (loaded : Loaded c p s) :
    ∃ called returned final, Prefix c p [0,1,2,3,4,5,6,7,8,9,10,11,12,13] s called ∧
      Slot.RISCV64.ClosedExecution (leafCall c).base (leafCall c).stop
        (Slot.RISCV64.PeerSafe (leafCall c) p) called
        ((Slot.RISCV64.path (leafCall c) p called).map (Slot.RISCV64.expectedEvent (leafCall c) p called)) returned ∧
      Prefix c p (gateSites c p s ++ [22,23,24,25,26,27]) returned final ∧ Stable p s final ∧
      final.regs.get? .PC = some c.caller ∧ final.regs.get? .x1 = some c.caller ∧
      final.regs.get? .x2 = some c.stack ∧ final.regs.get? .x10 = some 0#64 ∧
      mappedBytes (p.view final) c.output 8 = result c p s ∧
      Outside p s called [c.frame,c.out] ∧ Outside p s final [c.frame,c.out] := by
  obtain ⟨d, pre, active, node, desc, arg, words, frameD⟩ := make_descriptor b loaded
  let e := advanceRegister c.base 12 d .x13 c.temporary
  obtain ⟨temp, eActive, eOut⟩ := set_temporary b active
  have transfer (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) (out : r ≠ .x13) :
      e.regs.get? r = d.regs.get? r := advance_other _ 12 d .x13 r c.temporary pc next out
  obtain ⟨enter, stableCall, pc, rs, rd, ri, ro, rl, sp⟩ := setup_call b eActive
    ((transfer .x10 (by decide) (by decide) (by decide)).trans node)
    ((transfer .x11 (by decide) (by decide) (by decide)).trans desc)
    ((transfer .x12 (by decide) (by decide) (by decide)).trans arg) eOut
  let called := enterLeaf c.base e
  have callMem : called.mem = d.mem := rfl
  have loadedCall : Loaded c p called := active.loaded.memory callMem
  have newWords : SetupWords c p called := by
    have same : p.view called = p.view d := by simp only [Placement.view, callMem]
    exact ⟨by rw [same]; exact words.start, by rw [same]; exact words.count,
      by rw [same]; exact words.stride, by rw [same]; exact words.link,
      by rw [same]; exact words.node, by rw [same]; exact words.output⟩
  have frame : Outside p s called [c.frame,c.out] := frameD.trans (Outside.same callMem)
  obtain ⟨returned, run, stableReturn, _, memory⟩ :=
    Slot.RISCV64.closed_refinement (leaf_boundary b stableCall newWords) loadedCall.leaf pc rs rd ri ro rl
  have stack : returned.regs.get? .x2 = some c.descriptor :=
    (stableReturn.1.registers .x2 rfl).trans sp
  rw [callee_value b frame] at memory
  obtain ⟨returning, saved, savedNode, savedOutput, offset, returnedFrame⟩ :=
    after_leaf b (preserves stableCall stableReturn) loadedCall newWords stack (finished run) memory
  obtain ⟨final, post, stable, caller, link, restored, zero, output, outside⟩ :=
    suffix b returning saved savedNode savedOutput offset (frame.trans returnedFrame)
  exact ⟨called, returned, final, pre.append (.cons temp (.cons enter (.nil _))), run, post,
    stable, caller, link, restored, zero, output, frame, outside⟩

end Libp2p.Peer.RISCV64
