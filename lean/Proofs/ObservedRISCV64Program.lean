import Proofs.ObservedRISCV64Linear
import Reference.Observed

namespace Libp2p.Observed.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintPut.RISCV64 (Machine executeScalar aligned_offset patchWord patchByte address_offset)

def location (index : Nat) (bounded : index < sites.length := by decide) : Fin sites.length := ⟨index, bounded⟩

def instructionsAt (steps : List Nat) : List Site :=
  steps.filterMap (fun i => sites[i]?)

private theorem preserve_at {a b : Machine} {except : List ArgumentReg} (frame : Preserves a b except)
    (r : ArgumentReg) (outside : r ∉ except) {value : Address} (known : r.read a = some value) :
    r.read b = some value := (frame r outside).trans known

private theorem on_boundary {p : Placement} {s u : Machine} {out : Region} {a b : Address}
    (moment : Moment p s out a u) (equal : a = b) : Moment p s out b u := equal ▸ moment

private theorem next_location (base : Address) (i j : Fin sites.length)
    (difference : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    sequentialTarget base i = sitePC base j := by
  unfold sequentialTarget sitePC
  rw [address_offset, difference]

private def clearMem (p : Placement) (s : Machine) (out : Address) :=
  patchWord (patchWord (patchWord s (p.physical (out + 8#64)) 0)
    (p.physical (out + 16#64)) 0) (p.physical (out + 24#64)) 0

theorem setup_arguments {p : Placement} {s t : Machine} {base address selector out : Address}
    {inputs : List Region} {output : Region} (call : Invocation p s base inputs output)
    (moment : Moment p s output (sitePC base (location 0)) t)
    (addressReg : ArgumentReg.x10.read t = some address)
    (selectorReg : ArgumentReg.x11.read t = some selector)
    (outReg : ArgumentReg.x12.read t = some out)
    (selectorSpan : ∃ region ∈ inputs, Span region selector 8)
    (selectorAligned : selector.toNat % 8 = 0) :
    ∃ final, Replay base t (instructionsAt [0, 1, 2]) final ∧
      Moment p s output (sitePC base (location 3)) final ∧
      ArgumentReg.x11.read final = some address ∧ ArgumentReg.x10.read final = some out ∧
      ArgumentReg.x17.read final = some (mappedBytes (p.view s) selector 8) ∧ final.mem = t.mem := by
  have span : ∃ region ∈ inputs, Span region (selector + sign_extend (m := 64) (0 : BitVec 12)) 8 := by
    simpa only [show sign_extend (m := 64) (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero] using selectorSpan
  have aligned : (selector + sign_extend (m := 64) (0 : BitVec 12)).toNat % 8 = 0 := by
    simpa only [show sign_extend (m := 64) (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero] using selectorAligned
  have ⟨runA, stateA, selectA, memA, keepA⟩ :=
    linear_load_word call (location 0) moment .x17 selector 0 selectorReg span aligned rfl execute_read_selector
  have addrA := preserve_at keepA .x10 (by simp) addressReg
  have outA := preserve_at keepA .x12 (by simp) outReg
  have ⟨runB, stateB, addrB, memB, keepB⟩ :=
    linear_move call (location 1) (on_boundary stateA (next_location base _ _ rfl)) .x10 .x11 address addrA rfl
  have outB := preserve_at keepB .x12 (by simp) outA
  have ⟨runC, stateC, outC, memC, keepC⟩ :=
    linear_move call (location 2) (on_boundary stateB (next_location base _ _ rfl)) .x12 .x10 out outB rfl
  have selC := preserve_at keepC .x17 (by simp) (preserve_at keepB .x17 (by simp) selectA)
  refine ⟨_, runA.append (runB.append runC), on_boundary stateC (next_location base _ _ rfl),
    preserve_at keepC .x11 (by simp) addrB, outC, ?_, memC.trans (memB.trans memA)⟩
  simpa only [show sign_extend (m := 64) (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero] using selC

theorem setup_clears {p : Placement} {s t : Machine} {base out : Address}
    {inputs : List Region} {output : Region} (call : Invocation p s base inputs output)
    (moment : Moment p s output (sitePC base (location 3)) t)
    (outReg : ArgumentReg.x10.read t = some out)
    (span : ∀ off ∈ ([8, 16, 24] : List Nat), Span output (out + BitVec.ofNat 64 off) 8)
    (aligned : ∀ off ∈ ([8, 16, 24] : List Nat), (out + BitVec.ofNat 64 off).toNat % 8 = 0) :
    ∃ final, Replay base t (instructionsAt [3, 4, 5]) final ∧
      Moment p s output (sitePC base (location 6)) final ∧
      Preserves t final [] ∧ final.mem = (clearMem p t out).mem := by
  have ⟨runA, stateA, memA, keepA⟩ := linear_store_word call (location 3) moment out 0 8 outReg
    (span 8 (by simp)) (aligned 8 (by simp)) (.Regidx 0) rfl (fun after => execute_clear _ after 8)
  have outA := preserve_at keepA .x10 (by simp) outReg
  have ⟨runB, stateB, memB, keepB⟩ := linear_store_word call (location 4)
    (on_boundary stateA (next_location base _ _ rfl)) out 0 16 outA
    (span 16 (by simp)) (aligned 16 (by simp)) (.Regidx 0) rfl (fun after => execute_clear _ after 16)
  have outB := preserve_at keepB .x10 (by simp) outA
  have ⟨runC, stateC, memC, keepC⟩ := linear_store_word call (location 5)
    (on_boundary stateB (next_location base _ _ rfl)) out 0 24 outB
    (span 24 (by simp)) (aligned 24 (by simp)) (.Regidx 0) rfl (fun after => execute_clear _ after 24)
  refine ⟨_, runA.append (runB.append runC), on_boundary stateC (next_location base _ _ rfl),
    keepA.trans (keepB.trans keepC), memC.trans ?_⟩
  apply Libp2p.VarintPut.RISCV64.patchWord_mem_congr
  refine memB.trans ?_
  apply Libp2p.VarintPut.RISCV64.patchWord_mem_congr
  exact memA

theorem setup_family {p : Placement} {s t : Machine} {base address out : Address}
    {inputs : List Region} {output : Region} (call : Invocation p s base inputs output)
    (moment : Moment p s output (sitePC base (location 6)) t)
    (outReg : ArgumentReg.x10.read t = some out) (addrReg : ArgumentReg.x11.read t = some address)
    (span : ∃ region ∈ inputs, Span region address 8) (aligned : address.toNat % 8 = 0) :
    let family := mappedBytes (p.view s) address 8
    ∃ final, Replay base t (instructionsAt [6, 7, 8, 9, 10]) final ∧
      Moment p s output (sitePC base (location 11)) final ∧
      ArgumentReg.x12.read final = some (out + 8#64) ∧ ArgumentReg.x13.read final = some family ∧
      ArgumentReg.x14.read final = some 4 ∧ ArgumentReg.x15.read final = some 4 ∧
      ArgumentReg.x16.read final = some 6 ∧ final.mem = t.mem ∧
      (∀ r ∈ [.x10, .x11, .x17], ArgumentReg.read final r = ArgumentReg.read t r) := by
  have span' : ∃ region ∈ inputs, Span region (address + sign_extend (m := 64) (0 : BitVec 12)) 8 := by
    simpa only [show sign_extend (m := 64) (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero] using span
  have aligned' : (address + sign_extend (m := 64) (0 : BitVec 12)).toNat % 8 = 0 := by
    simpa only [show sign_extend (m := 64) (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero] using aligned
  have ⟨runA, stateA, cursorA, memA, keepA⟩ :=
    linear_addi call (location 6) moment .x10 .x12 out 8 outReg rfl
  have ⟨runB, stateB, familyB, memB, keepB⟩ :=
    linear_load_word call (location 7) (on_boundary stateA (next_location base _ _ rfl)) .x13 address 0
      (preserve_at keepA .x11 (by simp) addrReg) span' aligned' rfl execute_read_family
  have ⟨runC, stateC, tagC, memC, keepC⟩ :=
    linear_literal call (location 8) (on_boundary stateB (next_location base _ _ rfl)) .x14 4 rfl
  have ⟨runD, stateD, countD, memD, keepD⟩ :=
    linear_literal call (location 9) (on_boundary stateC (next_location base _ _ rfl)) .x15 4 rfl
  have ⟨runE, stateE, sixE, memE, keepE⟩ :=
    linear_literal call (location 10) (on_boundary stateD (next_location base _ _ rfl)) .x16 6 rfl
  refine ⟨_, runA.append (runB.append (runC.append (runD.append runE))),
    on_boundary stateE (next_location base _ _ rfl), ?_, ?_, ?_, ?_, sixE,
    memE.trans (memD.trans (memC.trans (memB.trans memA))), ?_⟩
  · exact preserve_at keepE .x12 (by simp) (preserve_at keepD .x12 (by simp)
      (preserve_at keepC .x12 (by simp) (preserve_at keepB .x12 (by simp) cursorA)))
  · have fact := preserve_at keepE .x13 (by simp) (preserve_at keepD .x13 (by simp)
      (preserve_at keepC .x13 (by simp) familyB))
    simpa only [show sign_extend (m := 64) (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero] using fact
  · exact preserve_at keepE .x14 (by simp) (preserve_at keepD .x14 (by simp) tagC)
  · exact preserve_at keepE .x15 (by simp) countD
  · intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;>
      exact (keepE _ (by simp)).trans ((keepD _ (by simp)).trans ((keepC _ (by simp)).trans
        ((keepB _ (by simp)).trans (keepA _ (by simp)))))

theorem setup_choose_family {p : Placement} {s t : Machine} {base family : Address}
    {inputs : List Region} {output : Region} (call : Invocation p s base inputs output)
    (moment : Moment p s output (sitePC base (location 11)) t)
    (familyReg : ArgumentReg.x13.read t = some family) (sixReg : ArgumentReg.x16.read t = some 6)
    (tagReg : ArgumentReg.x14.read t = some 4) (countReg : ArgumentReg.x15.read t = some 4) :
    let ipv6 := family = 6#64
    ∃ final, Replay base t (instructionsAt (if ipv6 then [11, 12, 13] else [11])) final ∧
      Moment p s output (sitePC base (location 14)) final ∧
      ArgumentReg.x14.read final = some (if ipv6 then 41 else 4) ∧
      ArgumentReg.x15.read final = some (if ipv6 then 16 else 4) ∧
      final.mem = t.mem ∧ Preserves t final [.x14, .x15] := by
  have dest : sitePC base (location 11) + sign_extend (m := 64) (10 : BitVec 13) =
      sitePC base (location 14) := by
    change base + 32#64 + 10#64 = base + 42#64
    exact (BitVec.add_assoc _ _ _).trans rfl
  have land : Sail.BitVec.access (sitePC base (location 14)) 0 = 0#1 :=
    aligned_offset base call.even 42 (by decide)
  have branch := linear_branch call (location 11) moment (.Regidx 13) (.Regidx 16) family 6 10 false
    (read_argument _ .x13 _ (prepared_read_argument _ .x13 _ familyReg))
    (read_argument _ .x16 _ (prepared_read_argument _ .x16 _ sixReg)) _ dest land rfl
  dsimp only at branch ⊢
  by_cases ipv6 : family = 6#64
  · have select : ((family == (6 : Address)) == false) = false := by change ((family == 6#64) == false) = false; rw [ipv6]; rfl
    simp only [select, Bool.false_eq_true, if_false] at branch
    simp only [ipv6, if_true]
    obtain ⟨runA, stateA, memA, keepA⟩ := branch
    obtain ⟨runB, stateB, tagB, memB, keepB⟩ := linear_literal call (location 12)
      (on_boundary stateA (next_location base _ _ rfl)) .x14 41 rfl
    obtain ⟨runC, stateC, countC, memC, keepC⟩ := linear_literal call (location 13)
      (on_boundary stateB (next_location base _ _ rfl)) .x15 16 rfl
    exact ⟨_, runA.append (runB.append runC), on_boundary stateC (next_location base _ _ rfl),
      preserve_at keepC .x14 (by simp) tagB, countC, memC.trans (memB.trans memA),
      keepA.trans (keepB.trans keepC)⟩
  · have select : ((family == (6 : Address)) == false) = true := by change ((family == 6#64) == false) = true; rw [beq_eq_false_iff_ne.mpr ipv6]; rfl
    simp only [select, if_true] at branch
    simp only [ipv6, if_false]
    obtain ⟨run, state, mem, keep⟩ := branch
    exact ⟨_, run, state, preserve_at keep .x14 (by simp) tagReg,
      preserve_at keep .x15 (by simp) countReg, mem, fun r _ => keep r (by simp)⟩

theorem setup_ip_copy {p : Placement} {s t : Machine} {base address out tag : Address}
    {inputs : List Region} {output : Region} (call : Invocation p s base inputs output)
    (moment : Moment p s output (sitePC base (location 14)) t)
    (cursor : ArgumentReg.x12.read t = some (out + 8#64))
    (addrReg : ArgumentReg.x11.read t = some address) (tagReg : ArgumentReg.x14.read t = some tag)
    (inside : output.Contains (out + 8#64)) :
    ∃ final, Replay base t (instructionsAt [14, 15, 16]) final ∧
      Moment p s output (sitePC base (location 17)) final ∧
      ArgumentReg.x12.read final = some (out + 9#64) ∧
      ArgumentReg.x13.read final = some (address + 16#64) ∧
      final.mem = t.mem.insert (p.physical (out + 8#64)).toNat (tag.truncate 8) ∧
      Preserves t final [.x12, .x13] := by
  have atTag : output.Contains (out + 8#64 + sign_extend (m := 64) (0 : BitVec 12)) := by
    simpa only [show sign_extend (m := 64) (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero] using inside
  obtain ⟨runA, stateA, memA, keepA⟩ :=
    linear_store_byte call (location 14) moment .x14 (out+8#64) tag 0 cursor tagReg atTag rfl
  obtain ⟨runB, stateB, cursorB, memB, keepB⟩ :=
    linear_addi call (location 15) (on_boundary stateA (next_location base _ _ rfl)) .x12 .x12 (out+8#64) 1
      (preserve_at keepA .x12 (by simp) cursor) rfl
  obtain ⟨runC, stateC, sourceC, memC, keepC⟩ :=
    linear_addi call (location 16) (on_boundary stateB (next_location base _ _ rfl)) .x11 .x13 address 16
      (preserve_at keepB .x11 (by simp) (preserve_at keepA .x11 (by simp) addrReg)) rfl
  refine ⟨_, runA.append (runB.append runC), on_boundary stateC (next_location base _ _ rfl), ?_,
    sourceC, memC.trans (memB.trans ?_), keepA.trans (keepB.trans keepC)⟩
  · have eq := preserve_at keepC .x12 (by simp) cursorB
    simpa only [show sign_extend (m := 64) (1 : BitVec 12) = 1#64 from rfl,
      BitVec.add_assoc, BitVec.reduceAdd] using eq
  · simpa only [show sign_extend (m := 64) (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero] using memA

private theorem emit_tag {p : Placement} {s t : Machine} {base cursor : Address}
    {inputs : List Region} {output : Region} (call : Invocation p s base inputs output)
    (literal store : Fin sites.length) (moment : Moment p s output (sitePC base literal) t)
    (adjacent : (siteAt literal).offset + (siteAt literal).encoding.width = (siteAt store).offset)
    (tag offset : BitVec 12) (cursorReg : ArgumentReg.x12.read t = some cursor)
    (inside : output.Contains (cursor + sign_extend (m := 64) offset))
    (lit : lower (siteAt literal).instr = .ITYPE (tag, .Regidx 0, .Regidx 14, .ADDI))
    (write : lower (siteAt store).instr = .STORE (offset, .Regidx 14, .Regidx 12, 1)) :
    ∃ final, Replay base t [siteAt literal, siteAt store] final ∧
      Moment p s output (sequentialTarget base store) final ∧
      final.mem = t.mem.insert (p.physical (cursor + sign_extend (m := 64) offset)).toNat ((sign_extend (m := 64) tag).truncate 8) ∧
      Preserves t final [.x14] := by
  obtain ⟨runA, stateA, tagA, memA, keepA⟩ := linear_literal call literal moment .x14 tag lit
  obtain ⟨runB, stateB, memB, keepB⟩ := linear_store_byte call store
    (on_boundary stateA (next_location base _ _ adjacent)) .x14 cursor (sign_extend (m := 64) tag) offset
    (preserve_at keepA .x12 (by simp) cursorReg) tagA inside write
  refine ⟨_, runA.append runB, stateB, memB.trans ?_, keepA.trans keepB⟩
  rw [memA]

private theorem emit_pair {p : Placement} {s t : Machine} {base cursor : Address}
    {inputs : List Region} {output : Region} (call : Invocation p s base inputs output)
    (a b c d : Fin sites.length) (moment : Moment p s output (sitePC base a) t)
    (ab : (siteAt a).offset + (siteAt a).encoding.width = (siteAt b).offset)
    (bc : (siteAt b).offset + (siteAt b).encoding.width = (siteAt c).offset)
    (cd : (siteAt c).offset + (siteAt c).encoding.width = (siteAt d).offset)
    (first second : BitVec 12) (cursorReg : ArgumentReg.x12.read t = some cursor)
    (inside : output.Contains cursor) (nextInside : output.Contains (cursor + 1#64))
    (litFirst : lower (siteAt a).instr = .ITYPE (first, .Regidx 0, .Regidx 14, .ADDI))
    (storeFirst : lower (siteAt b).instr = .STORE (0, .Regidx 14, .Regidx 12, 1))
    (litSecond : lower (siteAt c).instr = .ITYPE (second, .Regidx 0, .Regidx 14, .ADDI))
    (storeSecond : lower (siteAt d).instr = .STORE (1, .Regidx 14, .Regidx 12, 1)) :
    ∃ final, Replay base t [siteAt a, siteAt b, siteAt c, siteAt d] final ∧
      Moment p s output (sequentialTarget base d) final ∧
      final.mem = (t.mem.insert (p.physical cursor).toNat ((sign_extend (m := 64) first).truncate 8)).insert
        (p.physical (cursor + 1#64)).toNat ((sign_extend (m := 64) second).truncate 8) ∧ Preserves t final [.x14] := by
  have firstInside : output.Contains (cursor + sign_extend (m := 64) (0 : BitVec 12)) := by
    simpa only [show sign_extend (m := 64) (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero] using inside
  obtain ⟨_, runA, stateA, memA, keepA⟩ :=
    emit_tag call a b moment ab first 0 cursorReg firstInside litFirst storeFirst
  obtain ⟨_, runB, stateB, memB, keepB⟩ := emit_tag call c d
    (on_boundary stateA (next_location base _ _ bc)) cd second 1
    (preserve_at keepA .x12 (by simp) cursorReg) nextInside litSecond storeSecond
  refine ⟨_, runA.append runB, stateB, memB.trans ?_, fun r hr => (keepB r hr).trans (keepA r hr)⟩
  rw [memA, show sign_extend (m := 64) (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero]
  rfl

private theorem choose_transport {p : Placement} {s t : Machine} {base selector : Address}
    {inputs : List Region} {output : Region} (call : Invocation p s base inputs output)
    (moment : Moment p s output (sitePC base (location 23)) t)
    (read : ArgumentReg.x17.read t = some selector) :
    ∃ final, Replay base t (instructionsAt [23]) final ∧
      Moment p s output (sitePC base (if selector = 0 then location 24 else location 28)) final ∧
      final.mem = t.mem ∧ Preserves t final [] := by
  have dest : sitePC base (location 23) + sign_extend (m := 64) (14 : BitVec 13) =
      sitePC base (location 28) := by
    change base + 68#64 + 14#64 = base + 82#64
    exact (BitVec.add_assoc _ _ _).trans rfl
  have branch := linear_branch call (location 23) moment (.Regidx 17) (.Regidx 0) selector 0 14 false
    (read_argument _ .x17 _ (prepared_read_argument _ .x17 _ read)) rfl _ dest
    (aligned_offset base call.even 82 (by decide)) rfl
  dsimp only at branch
  by_cases zero : selector = 0
  · have select : ((selector == (0 : Address)) == false) = false := by rw [zero]; rfl
    simp only [select, Bool.false_eq_true, if_false] at branch
    obtain ⟨run, state, mem, keep⟩ := branch
    exact ⟨_, run, on_boundary state (by rw [if_pos zero]; exact next_location base _ _ rfl), mem, keep⟩
  · have select : ((selector == (0 : Address)) == false) = true := by
      rw [beq_eq_false_iff_ne.mpr zero]
      rfl
    simp only [select, if_true] at branch
    obtain ⟨run, state, mem, keep⟩ := branch
    exact ⟨_, run, on_boundary state (by rw [if_neg zero]), mem, keep⟩

private theorem transport_tcp {p : Placement} {s t : Machine} {base cursor : Address}
    {inputs : List Region} {output : Region} (call : Invocation p s base inputs output)
    (moment : Moment p s output (sitePC base (location 24)) t)
    (read : ArgumentReg.x12.read t = some cursor) (inside : output.Contains cursor) :
    ∃ final, Replay base t (instructionsAt [24, 25, 26, 27]) final ∧
      Moment p s output (sitePC base (location 33)) final ∧
      ArgumentReg.x12.read final = some (cursor + 1#64) ∧
      final.mem = t.mem.insert (p.physical cursor).toNat 6 ∧ Preserves t final [.x14, .x12] := by
  have inside' : output.Contains (cursor + sign_extend (m := 64) (0 : BitVec 12)) := by
    simpa only [show sign_extend (m := 64) (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero] using inside
  obtain ⟨_, runA, stateA, memA, keepA⟩ := emit_tag call (location 24) (location 25)
    moment rfl 6 0 read inside' rfl rfl
  obtain ⟨runB, stateB, cursorB, memB, keepB⟩ := linear_addi call (location 26)
    (on_boundary stateA (next_location base _ _ rfl)) .x12 .x12 cursor 1
    (preserve_at keepA .x12 (by simp) read) rfl
  let idx := location 27
  have state := on_boundary stateB (next_location base _ idx rfl)
  have atPC : (prepared base idx _).regs.get? .PC = some (sitePC base idx) :=
    (read_put_other _ _ _ _ (by decide)).trans state.2
  have dest : sitePC base idx + sign_extend (m := 64) (18 : BitVec 21) =
      sitePC base (location 33) := by
    change base + 80#64 + 18#64 = base + 98#64
    exact (BitVec.add_assoc _ _ _).trans rfl
  have compressed := (call.boundary.profile _ (state.1.prepared base idx).stable).1
  obtain ⟨runC, stateC, memC, keepC⟩ := linear_jump call idx state (sitePC base (location 33))
    (Libp2p.VarintPut.RISCV64.execute_relative_jump _ _ _ _ 18 atPC (read_put _ _ _) dest
      (aligned_offset base call.even 98 (by decide)) compressed)
  refine ⟨_, runA.append (runB.append runC), stateC,
    preserve_at keepC .x12 (by simp) cursorB, memC.trans (memB.trans ?_),
    keepA.trans (keepB.trans keepC)⟩
  simpa only [show sign_extend (m := 64) (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero] using memA

private theorem transport_udp {p : Placement} {s t : Machine} {base cursor : Address}
    {inputs : List Region} {output : Region} (call : Invocation p s base inputs output)
    (moment : Moment p s output (sitePC base (location 28)) t)
    (read : ArgumentReg.x12.read t = some cursor) (inside : output.Contains cursor)
    (nextInside : output.Contains (cursor + 1#64)) :
    ∃ final, Replay base t (instructionsAt [28, 29, 30, 31, 32]) final ∧
      Moment p s output (sitePC base (location 33)) final ∧
      ArgumentReg.x12.read final = some (cursor + 2#64) ∧
      final.mem = (t.mem.insert (p.physical cursor).toNat 145).insert (p.physical (cursor+1#64)).toNat 2 ∧
      Preserves t final [.x14, .x12] := by
  obtain ⟨_, runA, stateA, memA, keepA⟩ := emit_pair call (location 28) (location 29) (location 30) (location 31)
    moment rfl rfl rfl 145 2 read inside nextInside rfl rfl rfl rfl
  obtain ⟨runB, stateB, cursorB, memB, keepB⟩ := linear_addi call (location 32)
    (on_boundary stateA (next_location base _ _ rfl)) .x12 .x12 cursor 2
    (preserve_at keepA .x12 (by simp) read) rfl
  exact ⟨_, runA.append runB, on_boundary stateB (next_location base _ _ rfl), cursorB,
    memB.trans memA, keepA.trans keepB⟩

theorem emit_port {p : Placement} {s t : Machine} {base cursor address : Address}
    {inputs : List Region} {output : Region} (call : Invocation p s base inputs output)
    (moment : Moment p s output (sitePC base (location 33)) t)
    (addrReg : ArgumentReg.x11.read t = some address) (curReg : ArgumentReg.x12.read t = some cursor)
    (span : ∃ r ∈ inputs, Span r (address + 8#64) 8)
    (aligned : (address + 8#64).toNat % 8 = 0)
    (inside : output.Contains cursor) (nextInside : output.Contains (cursor + 1#64)) :
    let port := mappedBytes (p.view s) (address + 8#64) 8
    ∃ final, Replay base t (instructionsAt [33, 34, 35, 36, 37]) final ∧
      Moment p s output (sitePC base (location 38)) final ∧
      ArgumentReg.x12.read final = some (cursor + 2#64) ∧
      final.mem = (t.mem.insert (p.physical cursor).toNat ((port >>> 8).truncate 8)).insert
        (p.physical (cursor + 1#64)).toNat (port.truncate 8) ∧ Preserves t final [.x14, .x15, .x12] := by
  let port := mappedBytes (p.view s) (address + 8#64) 8
  obtain ⟨runA, stateA, portA, memA, keepA⟩ :=
    linear_load_word call (location 33) moment .x14 address 8 addrReg span aligned rfl execute_read_port
  let idx := location 34
  have state := on_boundary stateA (next_location base _ idx rfl)
  have shifted := linear_register call idx state .x15 (port >>> 8)
    (execute_port_shift _ port (prepared_read_argument _ .x14 _ portA))
  obtain ⟨runB, stateB, highB, memB, keepB⟩ := shifted
  have cursorB := preserve_at keepB .x12 (by simp) (preserve_at keepA .x12 (by simp) curReg)
  have lowB := preserve_at keepB .x14 (by simp) portA
  have inside' : output.Contains (cursor + sign_extend (m := 64) (0 : BitVec 12)) := by
    simpa only [show sign_extend (m := 64) (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero] using inside
  obtain ⟨runC, stateC, memC, keepC⟩ := linear_store_byte call (location 35)
    (on_boundary stateB (next_location base _ _ rfl)) .x15 cursor (port >>> 8) 0 cursorB highB inside' rfl
  obtain ⟨runD, stateD, memD, keepD⟩ := linear_store_byte call (location 36)
    (on_boundary stateC (next_location base _ _ rfl)) .x14 cursor port 1
    (preserve_at keepC .x12 (by simp) cursorB) (preserve_at keepC .x14 (by simp) lowB) nextInside rfl
  obtain ⟨runE, stateE, cursorE, memE, keepE⟩ := linear_addi call (location 37)
    (on_boundary stateD (next_location base _ _ rfl)) .x12 .x12 cursor 2
    (preserve_at keepD .x12 (by simp) (preserve_at keepC .x12 (by simp) cursorB)) rfl
  refine ⟨_, runA.append (runB.append (runC.append (runD.append runE))),
    on_boundary stateE (next_location base _ _ rfl), cursorE, memE.trans (memD.trans ?_),
    keepA.trans (keepB.trans (keepC.trans (keepD.trans keepE)))⟩
  rw [memC, memB, memA, show sign_extend (m := 64) (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero]
  rfl

theorem emit_quic {p : Placement} {s t : Machine} {base cursor selector : Address}
    {inputs : List Region} {output : Region} (call : Invocation p s base inputs output)
    (moment : Moment p s output (sitePC base (location 38)) t)
    (selectorReg : ArgumentReg.x17.read t = some selector) (curReg : ArgumentReg.x12.read t = some cursor)
    (inside : output.Contains cursor) (nextInside : output.Contains (cursor + 1#64)) :
    let tcp := selector = 0
    ∃ final, Replay base t (instructionsAt (if tcp then [38] else [38, 39, 40, 41, 42, 43])) final ∧
      Moment p s output (sitePC base (location 44)) final ∧
      ArgumentReg.x12.read final = some (if tcp then cursor else cursor + 2#64) ∧
      final.mem = (if tcp then t.mem else (t.mem.insert (p.physical cursor).toNat 205).insert
        (p.physical (cursor + 1#64)).toNat 3) ∧ Preserves t final [.x14, .x12] := by
  have dest : sitePC base (location 38) + sign_extend (m := 64) (20 : BitVec 13) =
      sitePC base (location 44) := by
    change base + 114#64 + 20#64 = base + 134#64
    exact (BitVec.add_assoc _ _ _).trans rfl
  have branch := linear_branch call (location 38) moment (.Regidx 17) (.Regidx 0) selector 0 20 true
    (read_argument _ .x17 _ (prepared_read_argument _ .x17 _ selectorReg)) rfl _ dest
    (aligned_offset base call.even 134 (by decide)) rfl
  dsimp only at branch ⊢
  by_cases zero : selector = 0
  · have select : ((selector == (0 : Address)) == true) = true := by rw [zero]; rfl
    simp only [select, if_true] at branch
    simp only [zero, if_true]
    obtain ⟨run, state, mem, keep⟩ := branch
    exact ⟨_, run, state, preserve_at keep .x12 (by simp) curReg, mem, fun r _ => keep r (by simp)⟩
  · have select : ((selector == (0 : Address)) == true) = false := by
      rw [beq_eq_false_iff_ne.mpr zero]
      rfl
    simp only [select, Bool.false_eq_true, if_false] at branch
    simp only [zero, if_false]
    obtain ⟨runA, stateA, memA, keepA⟩ := branch
    obtain ⟨_, runB, stateB, memB, keepB⟩ := emit_pair call (location 39) (location 40) (location 41) (location 42)
      (on_boundary stateA (next_location base _ _ rfl)) rfl rfl rfl 205 3
      (preserve_at keepA .x12 (by simp) curReg) inside nextInside rfl rfl rfl rfl
    obtain ⟨runC, stateC, cursorC, memC, keepC⟩ := linear_addi call (location 43)
      (on_boundary stateB (next_location base _ _ rfl)) .x12 .x12 cursor 2
      (preserve_at keepB .x12 (by simp) (preserve_at keepA .x12 (by simp) curReg)) rfl
    refine ⟨_, runA.append (runB.append runC), on_boundary stateC (next_location base _ _ rfl),
      cursorC, memC.trans (memB.trans ?_), keepA.trans (keepB.trans keepC)⟩
    rw [memA]
    rfl

#print axioms emit_quic

#print axioms emit_port

#print axioms choose_transport
#print axioms transport_tcp
#print axioms transport_udp

#print axioms emit_pair

#print axioms setup_ip_copy

#print axioms setup_choose_family

#print axioms setup_family

#print axioms setup_arguments
#print axioms setup_clears

end Libp2p.Observed.RISCV64
