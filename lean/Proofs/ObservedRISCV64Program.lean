import Proofs.ObservedRISCV64Linear
import Reference.Observed

namespace Libp2p.Observed.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintPut.RISCV64 (Machine executeScalar aligned_offset patchWord patchByte address_offset applyPeerWrites)

def location (index : Nat) (bounded : index < sites.length := by decide) : Fin sites.length := ⟨index, bounded⟩

def instructionsAt (steps : List Nat) : List Site :=
  steps.filterMap (fun i => sites[i]?)

private theorem zeroOffset : sign_extend (m := 64) (0 : BitVec 12) = 0#64 := rfl

private def pairWrites (cursor : Address) : List DataAccess :=
  [⟨cursor, 1, true⟩, ⟨cursor + 1#64, 1, true⟩]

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

def clearMem (p : Placement) (s : Machine) (out : Address) :=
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
    ∃ final, ObservedReplay base (PeerSafe p base inputs output) t (instructionsAt [0, 1, 2]) [⟨selector, 8, false⟩] final ∧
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
  refine ⟨_, by simpa only [List.append_nil, zeroOffset, BitVec.add_zero] using (runA.append (runB.append runC)), on_boundary stateC (next_location base _ _ rfl),
    preserve_at keepC .x11 (by simp) addrB, outC, ?_, memC.trans (memB.trans memA)⟩
  simpa only [show sign_extend (m := 64) (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero] using selC

theorem setup_clears {p : Placement} {s t : Machine} {base out : Address}
    {inputs : List Region} {output : Region} (call : Invocation p s base inputs output)
    (moment : Moment p s output (sitePC base (location 3)) t)
    (outReg : ArgumentReg.x10.read t = some out)
    (span : ∀ off ∈ ([8, 16, 24] : List Nat), Span output (out + BitVec.ofNat 64 off) 8)
    (aligned : ∀ off ∈ ([8, 16, 24] : List Nat), (out + BitVec.ofNat 64 off).toNat % 8 = 0) :
    ∃ final, ObservedReplay base (PeerSafe p base inputs output) t (instructionsAt [3, 4, 5]) [⟨out + 8#64, 8, true⟩, ⟨out + 16#64, 8, true⟩, ⟨out + 24#64, 8, true⟩] final ∧
      Moment p s output (sitePC base (location 6)) final ∧
      Preserves t final [] ∧ final.mem = (clearMem p t out).mem := by
  have ⟨runA, stateA, memA, keepA⟩ := linear_store_word call (location 3) moment out 0 8 outReg
    (span 8 (by simp)) (aligned 8 (by simp)) (.Regidx 0) rfl (fun u after _ => execute_clear u after 8)
  have outA := preserve_at keepA .x10 (by simp) outReg
  have ⟨runB, stateB, memB, keepB⟩ := linear_store_word call (location 4)
    (on_boundary stateA (next_location base _ _ rfl)) out 0 16 outA
    (span 16 (by simp)) (aligned 16 (by simp)) (.Regidx 0) rfl (fun u after _ => execute_clear u after 16)
  have outB := preserve_at keepB .x10 (by simp) outA
  have ⟨runC, stateC, memC, keepC⟩ := linear_store_word call (location 5)
    (on_boundary stateB (next_location base _ _ rfl)) out 0 24 outB
    (span 24 (by simp)) (aligned 24 (by simp)) (.Regidx 0) rfl (fun u after _ => execute_clear u after 24)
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
    ∃ final, ObservedReplay base (PeerSafe p base inputs output) t (instructionsAt [6, 7, 8, 9, 10]) [⟨address, 8, false⟩] final ∧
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
  refine ⟨_, by simpa only [List.append_nil, zeroOffset, BitVec.add_zero] using (runA.append (runB.append (runC.append (runD.append runE)))),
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
    ∃ final, ObservedReplay base (PeerSafe p base inputs output) t (instructionsAt (if ipv6 then [11, 12, 13] else [11])) [] final ∧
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
    (fun writes => read_argument _ .x13 _ (prepared_read_peers _ .x13 _ familyReg writes))
    (fun writes => read_argument _ .x16 _ (prepared_read_peers _ .x16 _ sixReg writes)) _ dest land rfl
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
    ∃ final, ObservedReplay base (PeerSafe p base inputs output) t (instructionsAt [14, 15, 16]) [⟨out + 8#64, 1, true⟩] final ∧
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
  refine ⟨_, by simpa only [List.append_nil, zeroOffset, BitVec.add_zero] using (runA.append (runB.append runC)), on_boundary stateC (next_location base _ _ rfl), ?_,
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
    ∃ final, ObservedReplay base (PeerSafe p base inputs output) t [siteAt literal, siteAt store] [⟨cursor + sign_extend (m := 64) offset, 1, true⟩] final ∧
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
    ∃ final, ObservedReplay base (PeerSafe p base inputs output) t [siteAt a, siteAt b, siteAt c, siteAt d] (pairWrites cursor) final ∧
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
  refine ⟨_, by simpa only [pairWrites, zeroOffset, BitVec.add_zero] using runA.append runB, stateB, memB.trans ?_, fun r hr => (keepB r hr).trans (keepA r hr)⟩
  rw [memA, show sign_extend (m := 64) (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero]
  rfl

private theorem choose_transport {p : Placement} {s t : Machine} {base selector : Address}
    {inputs : List Region} {output : Region} (call : Invocation p s base inputs output)
    (moment : Moment p s output (sitePC base (location 23)) t)
    (read : ArgumentReg.x17.read t = some selector) :
    ∃ final, ObservedReplay base (PeerSafe p base inputs output) t (instructionsAt [23]) [] final ∧
      Moment p s output (sitePC base (if selector = 0 then location 24 else location 28)) final ∧
      final.mem = t.mem ∧ Preserves t final [] := by
  have dest : sitePC base (location 23) + sign_extend (m := 64) (14 : BitVec 13) =
      sitePC base (location 28) := by
    change base + 68#64 + 14#64 = base + 82#64
    exact (BitVec.add_assoc _ _ _).trans rfl
  have branch := linear_branch call (location 23) moment (.Regidx 17) (.Regidx 0) selector 0 14 false
    (fun writes => read_argument _ .x17 _ (prepared_read_peers _ .x17 _ read writes)) (fun _ => rfl) _ dest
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
    ∃ final, ObservedReplay base (PeerSafe p base inputs output) t (instructionsAt [24, 25, 26, 27]) [⟨cursor, 1, true⟩] final ∧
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
  have dest : sitePC base idx + sign_extend (m := 64) (18 : BitVec 21) =
      sitePC base (location 33) := by
    change base + 80#64 + 18#64 = base + 98#64
    exact (BitVec.add_assoc _ _ _).trans rfl
  obtain ⟨runC, stateC, memC, keepC⟩ := linear_jump call idx state (sitePC base (location 33)) trivial (by
    intro writes _ u stable
    have atPC : u.regs.get? .PC = some (sitePC base idx) := by
      rw [prepared_regs_peers]
      exact (read_put_other _ _ _ _ (by decide)).trans state.2
    exact Libp2p.VarintPut.RISCV64.execute_relative_jump _ _ _ _ 18 atPC (read_put _ _ _) dest
      (aligned_offset base call.even 98 (by decide)) (call.boundary.profile u stable).1)
  refine ⟨_, by simpa only [List.append_nil, zeroOffset, BitVec.add_zero] using (runA.append (runB.append runC)), stateC,
    preserve_at keepC .x12 (by simp) cursorB, memC.trans (memB.trans ?_),
    keepA.trans (keepB.trans keepC)⟩
  simpa only [show sign_extend (m := 64) (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero] using memA

private theorem transport_udp {p : Placement} {s t : Machine} {base cursor : Address}
    {inputs : List Region} {output : Region} (call : Invocation p s base inputs output)
    (moment : Moment p s output (sitePC base (location 28)) t)
    (read : ArgumentReg.x12.read t = some cursor) (inside : output.Contains cursor)
    (nextInside : output.Contains (cursor + 1#64)) :
    ∃ final, ObservedReplay base (PeerSafe p base inputs output) t (instructionsAt [28, 29, 30, 31, 32]) (pairWrites cursor) final ∧
      Moment p s output (sitePC base (location 33)) final ∧
      ArgumentReg.x12.read final = some (cursor + 2#64) ∧
      final.mem = (t.mem.insert (p.physical cursor).toNat 145).insert (p.physical (cursor+1#64)).toNat 2 ∧
      Preserves t final [.x14, .x12] := by
  obtain ⟨_, runA, stateA, memA, keepA⟩ := emit_pair call (location 28) (location 29) (location 30) (location 31)
    moment rfl rfl rfl 145 2 read inside nextInside rfl rfl rfl rfl
  obtain ⟨runB, stateB, cursorB, memB, keepB⟩ := linear_addi call (location 32)
    (on_boundary stateA (next_location base _ _ rfl)) .x12 .x12 cursor 2
    (preserve_at keepA .x12 (by simp) read) rfl
  exact ⟨_, by simpa only [List.append_nil] using runA.append runB, on_boundary stateB (next_location base _ _ rfl), cursorB,
    memB.trans memA, keepA.trans keepB⟩

theorem emit_port {p : Placement} {s t : Machine} {base cursor address : Address}
    {inputs : List Region} {output : Region} (call : Invocation p s base inputs output)
    (moment : Moment p s output (sitePC base (location 33)) t)
    (addrReg : ArgumentReg.x11.read t = some address) (curReg : ArgumentReg.x12.read t = some cursor)
    (span : ∃ r ∈ inputs, Span r (address + 8#64) 8)
    (aligned : (address + 8#64).toNat % 8 = 0)
    (inside : output.Contains cursor) (nextInside : output.Contains (cursor + 1#64)) :
    let port := mappedBytes (p.view s) (address + 8#64) 8
    ∃ final, ObservedReplay base (PeerSafe p base inputs output) t (instructionsAt [33, 34, 35, 36, 37]) (⟨address + 8#64, 8, false⟩ :: pairWrites cursor) final ∧
      Moment p s output (sitePC base (location 38)) final ∧
      ArgumentReg.x12.read final = some (cursor + 2#64) ∧
      final.mem = (t.mem.insert (p.physical cursor).toNat ((port >>> 8).truncate 8)).insert
        (p.physical (cursor + 1#64)).toNat (port.truncate 8) ∧ Preserves t final [.x14, .x15, .x12] := by
  let port := mappedBytes (p.view s) (address + 8#64) 8
  obtain ⟨runA, stateA, portA, memA, keepA⟩ :=
    linear_load_word call (location 33) moment .x14 address 8 addrReg span aligned rfl execute_read_port
  let idx := location 34
  have state := on_boundary stateA (next_location base _ idx rfl)
  have shifted := linear_register call idx state .x15 (port >>> 8) (dataAccess_none _ (show NoData (siteAt idx) from trivial))
    (fun writes _ _ => execute_port_shift _ port (prepared_read_peers _ .x14 _ portA writes))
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
  refine ⟨_, by simpa only [List.append_nil, zeroOffset, BitVec.add_zero] using (runA.append (runB.append (runC.append (runD.append runE)))),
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
    ∃ final, ObservedReplay base (PeerSafe p base inputs output) t (instructionsAt (if tcp then [38] else [38, 39, 40, 41, 42, 43])) (if tcp then [] else pairWrites cursor) final ∧
      Moment p s output (sitePC base (location 44)) final ∧
      ArgumentReg.x12.read final = some (if tcp then cursor else cursor + 2#64) ∧
      final.mem = (if tcp then t.mem else (t.mem.insert (p.physical cursor).toNat 205).insert
        (p.physical (cursor + 1#64)).toNat 3) ∧ Preserves t final [.x14, .x12] := by
  have dest : sitePC base (location 38) + sign_extend (m := 64) (20 : BitVec 13) =
      sitePC base (location 44) := by
    change base + 114#64 + 20#64 = base + 134#64
    exact (BitVec.add_assoc _ _ _).trans rfl
  have branch := linear_branch call (location 38) moment (.Regidx 17) (.Regidx 0) selector 0 20 true
    (fun writes => read_argument _ .x17 _ (prepared_read_peers _ .x17 _ selectorReg writes)) (fun _ => rfl) _ dest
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
    refine ⟨_, by simpa only [List.append_nil] using runA.append (runB.append runC), on_boundary stateC (next_location base _ _ rfl),
      cursorC, memC.trans (memB.trans ?_), keepA.trans (keepB.trans keepC)⟩
    rw [memA]
    rfl

private theorem write_length {p : Placement} {s t : Machine} {base cursor out : Address}
    {inputs : List Region} {output : Region} (call : Invocation p s base inputs output)
    (moment : Moment p s output (sitePC base (location 44)) t)
    (outReg : ArgumentReg.x10.read t = some out) (curReg : ArgumentReg.x12.read t = some cursor)
    (span : Span output out 8) (aligned : out.toNat % 8 = 0) :
    ∃ final, ObservedReplay base (PeerSafe p base inputs output) t (instructionsAt [44, 45, 46]) [⟨out, 8, true⟩] final ∧
      Moment p s output (sitePC base (location 47)) final ∧
      final.mem = (patchWord t (p.physical out) (cursor - out - 8#64)).mem := by
  let idx := location 44
  have subtracted := linear_register call idx moment .x12 (cursor - out) (dataAccess_none _ (show NoData (siteAt idx) from trivial))
    (fun writes _ _ => execute_sub _ _ (.Regidx 10) (.Regidx 12) (.Regidx 12) cursor out
      (read_argument _ .x12 _ (prepared_read_peers _ .x12 _ curReg writes))
      (read_argument _ .x10 _ (prepared_read_peers _ .x10 _ outReg writes))
      (write_argument _ .x12 _))
  obtain ⟨runA, stateA, lenA, memA, keepA⟩ := subtracted
  obtain ⟨runB, stateB, lenB, memB, keepB⟩ := linear_addi call (location 45)
    (on_boundary stateA (next_location base _ _ rfl)) .x12 .x12 (cursor-out) (-8) lenA rfl
  have known : ArgumentReg.x12.read (advanceArg base (location 45)
      (advanceArg base idx t .x12 (cursor - out)) .x12 (cursor - out + sign_extend (m := 64) (-8 : BitVec 12))) =
      some (cursor - out - 8#64) := by
    simpa only [BitVec.sub_eq_add_neg, show sign_extend (m := 64) (-8 : BitVec 12) = -8#64 from rfl] using lenB
  have span' : Span output (out + sign_extend (m := 64) (0 : BitVec 12)) 8 := by
    simpa only [show sign_extend (m := 64) (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero] using span
  have aligned' : (out + sign_extend (m := 64) (0 : BitVec 12)).toNat % 8 = 0 := by
    simpa only [show sign_extend (m := 64) (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero] using aligned
  obtain ⟨runC, stateC, memC, _⟩ := linear_store_word call (location 46)
    (on_boundary stateB (next_location base _ _ rfl)) out (cursor - out - 8#64) 0
    (preserve_at keepB .x10 (by simp) (preserve_at keepA .x10 (by simp) outReg))
    span' aligned' (.Regidx 12) rfl
    (fun u after same => execute_store_length u after _ (same.trans (prepared_read_argument _ .x12 _ known)))
  refine ⟨_, by simpa only [List.append_nil, zeroOffset, BitVec.add_zero] using (runA.append (runB.append runC)), on_boundary stateC (next_location base _ _ rfl), memC.trans ?_⟩
  rw [show sign_extend (m := 64) (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero]
  exact Libp2p.VarintPut.RISCV64.patchWord_mem_congr _ _ _ _ (memB.trans memA)

theorem emit_return {p : Placement} {s t : Machine} {base returnTo : Address}
    {inputs : List Region} {output : Region} (call : Invocation p s base inputs output)
    (moment : Moment p s output (sitePC base (location 47)) t)
    (link : s.regs.get? .x1 = some returnTo) (aligned : Sail.BitVec.access returnTo 0 = 0#1) :
    ∃ final, ObservedReplay base (PeerSafe p base inputs output) t (instructionsAt [47, 48]) [] final ∧ Moment p s output returnTo final ∧
      ArgumentReg.x10.read final = some 0 ∧ final.mem = t.mem := by
  obtain ⟨runA, stateA, zeroA, memA, _⟩ := linear_literal call (location 47) moment .x10 0 rfl
  let idx := location 48
  have state := on_boundary stateA (next_location base _ idx rfl)
  obtain ⟨runB, stateB, memB, keepB⟩ := linear_jump call idx state returnTo trivial (by
    intro _ _ u stable
    have known := (stable.1.registers .x1 (by decide)).trans link
    obtain ⟨compressed, landing⟩ := call.boundary.profile u stable
    exact Libp2p.VarintPut.RISCV64.execute_return u _ _ known (read_put _ _ _) aligned compressed landing)
  exact ⟨_, runA.append runB, stateB, preserve_at keepB .x10 (by simp) zeroA, memB.trans memA⟩

def inputRegions (address selector : Address) : List Region := [⟨address, 32⟩, ⟨selector, 8⟩]

def outputRegion (out : Address) : Region := ⟨out, 32⟩

structure Entry (p : Placement) (s : Machine) (base address selector out returnTo : Address) : Prop where
  invocation : Invocation p s base (inputRegions address selector) (outputRegion out)
  atPC : s.regs.get? .PC = some base
  addressReg : ArgumentReg.x10.read s = some address
  selectorReg : ArgumentReg.x11.read s = some selector
  outputReg : ArgumentReg.x12.read s = some out
  link : s.regs.get? .x1 = some returnTo
  returnAligned : Sail.BitVec.access returnTo 0 = 0#1
  returnOutside : ∀ site ∈ sites, base + BitVec.ofNat 64 site.offset ≠ returnTo
  addressValid : Region.Valid ⟨address, 32⟩
  selectorValid : Region.Valid ⟨selector, 8⟩
  outputValid : (outputRegion out).Valid
  addressAligned : address.toNat % 8 = 0
  selectorAligned : selector.toNat % 8 = 0
  outputAligned : out.toNat % 8 = 0

private theorem in_region {base : Address} {size : Nat} (valid : Region.Valid ⟨base, size⟩)
    {i : Nat} (hi : i < size) : Region.Contains ⟨base, size⟩ (base + BitVec.ofNat 64 i) :=
  Libp2p.VarintPut.RISCV64.region_contains_offset _ valid i hi

private theorem region_span {base : Address} {size : Nat} (valid : Region.Valid ⟨base, size⟩)
    {i width : Nat} (inside : i + width ≤ size) :
    Span ⟨base, size⟩ (base + BitVec.ofNat 64 i) width := by
  intro off ho
  rw [address_offset]
  exact in_region valid (by omega)

private theorem aligned_word_offset (base : Address) (aligned : base.toNat % 8 = 0)
    (off : Nat) (offAligned : off % 8 = 0) : (base + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64), Nat.add_mod,
    Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64), aligned, offAligned]

def ipSize (family : Address) : Nat := if family = 6 then 16 else 4

def ipTag (family : Address) : BitVec 8 := if family = 6 then 41 else 4

def ipMemory (p : Placement) (s : Machine) (address out : Address) :=
  let family := mappedBytes (p.view s) address 8
  let zeroed := clearMem p s out
  let tagged := patchByte zeroed (p.physical (out + 8#64)) (ipTag family)
  copyData p s (address + 16#64) (out + 9#64) (ipSize family) tagged

def ipSetupPath (family : Address) : List Site :=
  instructionsAt [0, 1, 2] ++ (instructionsAt [3, 4, 5] ++ (instructionsAt [6, 7, 8, 9, 10] ++
    (instructionsAt (if family = (6 : Address) then [11, 12, 13] else [11]) ++ instructionsAt [14, 15, 16])))

def ipPath (family : Address) : List Site :=
  ipSetupPath family ++ (List.replicate (ipSize family) copySites).flatten

private def ipSetupAccesses (address selector out : Address) : List DataAccess :=
  [⟨selector, 8, false⟩, ⟨out + 8#64, 8, true⟩, ⟨out + 16#64, 8, true⟩,
    ⟨out + 24#64, 8, true⟩, ⟨address, 8, false⟩, ⟨out + 8#64, 1, true⟩]

private def ipAccesses (address selector out : Address) (size : Nat) : List DataAccess :=
  ipSetupAccesses address selector out ++ copyAccesses (address + 16#64) (out + 9#64) size

private theorem prepare_ip {p : Placement} {s : Machine} {base address selector out returnTo : Address}
    (entry : Entry p s base address selector out returnTo) :
    let family := mappedBytes (p.view s) address 8
    let select := mappedBytes (p.view s) selector 8
    ∃ final steps, ObservedReplay base (PeerSafe p base (inputRegions address selector) (outputRegion out)) s steps (ipSetupAccesses address selector out) final ∧ steps.length ≤ 17 ∧ steps = ipSetupPath family ∧
      Moment p s (outputRegion out) (sitePC base (location 17)) final ∧
      ArgumentReg.x10.read final = some out ∧ ArgumentReg.x11.read final = some address ∧
      ArgumentReg.x12.read final = some (out + 9#64) ∧ ArgumentReg.x13.read final = some (address + 16#64) ∧
      ArgumentReg.x15.read final = some (BitVec.ofNat 64 (ipSize family)) ∧
      ArgumentReg.x17.read final = some select ∧ final.mem =
        (patchByte (clearMem p s out) (p.physical (out + 8#64)) (ipTag family)).mem := by
  let call := entry.invocation
  have moment : Moment p s (outputRegion out) (sitePC base (location 0)) s := by
    refine ⟨Frame.refl _ _ _, ?_⟩
    change s.regs.get? .PC = some (base + 0#64)
    simpa only [BitVec.add_zero] using entry.atPC
  have selectorSpan : ∃ r ∈ inputRegions address selector, Span r selector 8 := by
    refine ⟨⟨selector, 8⟩, by simp [inputRegions], ?_⟩
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using region_span entry.selectorValid (i := 0) (width := 8) (by decide)
  obtain ⟨argState, runA, stateA, addrA, outA, selectA, memA⟩ := setup_arguments call moment entry.addressReg
    entry.selectorReg entry.outputReg selectorSpan entry.selectorAligned
  obtain ⟨_, runB, stateB, keepB, memB⟩ := setup_clears call stateA outA
    (fun off listed => region_span entry.outputValid (by simp at listed; omega))
    (fun off listed => aligned_word_offset _ entry.outputAligned off (by simp at listed; omega))
  have familySpan : ∃ r ∈ inputRegions address selector, Span r address 8 := by
    refine ⟨⟨address, 32⟩, by simp [inputRegions], ?_⟩
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using region_span entry.addressValid (i := 0) (width := 8) (by decide)
  obtain ⟨_, runC, stateC, cursorC, familyC, tagC, countC, sixC, memC, keepC⟩ := setup_family call stateB
    (preserve_at keepB .x10 (by simp) outA) (preserve_at keepB .x11 (by simp) addrA) familySpan entry.addressAligned
  obtain ⟨_, runD, stateD, tagD, countD, memD, keepD⟩ := setup_choose_family call stateC familyC sixC tagC countC
  have cursorD := preserve_at keepD .x12 (by simp) cursorC
  have addrD := preserve_at keepD .x11 (by simp) ((keepC .x11 (by simp)).trans (preserve_at keepB .x11 (by simp) addrA))
  have selectD := preserve_at keepD .x17 (by simp) ((keepC .x17 (by simp)).trans (preserve_at keepB .x17 (by simp) selectA))
  have outD := preserve_at keepD .x10 (by simp) ((keepC .x10 (by simp)).trans (preserve_at keepB .x10 (by simp) outA))
  obtain ⟨_, runE, stateE, cursorE, sourceE, memE, keepE⟩ := setup_ip_copy call stateD cursorD addrD tagD
    (in_region entry.outputValid (i := 8) (by decide))
  refine ⟨_, _, runA.append (runB.append (runC.append (runD.append runE))), ?_, rfl, stateE,
    preserve_at keepE .x10 (by simp) outD, preserve_at keepE .x11 (by simp) addrD, cursorE, sourceE,
    preserve_at keepE .x15 (by simp) ?_, preserve_at keepE .x17 (by simp) selectD, ?_⟩
  · by_cases chosen : mappedBytes (p.view s) address 8 = 6#64
    · rw [if_pos chosen]
      decide
    · rw [if_neg chosen]
      decide
  · unfold ipSize
    change ArgumentReg.x15.read _ = some (BitVec.ofNat 64 (if mappedBytes (p.view s) address 8 = 6#64 then 16 else 4))
    by_cases chosen : mappedBytes (p.view s) address 8 = 6#64
    · rw [if_pos chosen] at countD ⊢
      exact countD
    · rw [if_neg chosen] at countD ⊢
      exact countD
  · rw [memE, memD, memC, memB]
    change ((clearMem p _ out).mem.insert _ _) = _
    have same : (clearMem p argState out).mem = (clearMem p s out).mem := by
      unfold clearMem
      iterate 3 apply Libp2p.VarintPut.RISCV64.patchWord_mem_congr
      exact memA
    rw [same]
    change _ = (clearMem p s out).mem.insert _ _
    congr 1
    unfold ipTag
    by_cases chosen : mappedBytes (p.view s) address 8 = 6#64
    · rw [if_pos chosen, if_pos (show mappedBytes (p.view s) address 8 = (6 : Address) from chosen)]; rfl
    · rw [if_neg chosen, if_neg (show mappedBytes (p.view s) address 8 ≠ (6 : Address) from chosen)]; rfl

private theorem ip_size_cases (family : Address) : ipSize family = 4 ∨ ipSize family = 16 := by
  unfold ipSize
  split <;> simp

private theorem run_ip {p : Placement} {s : Machine} {base address selector out returnTo : Address}
    (entry : Entry p s base address selector out returnTo) :
    let size := ipSize (mappedBytes (p.view s) address 8)
    let select := mappedBytes (p.view s) selector 8
    ∃ final steps, ObservedReplay base (PeerSafe p base (inputRegions address selector) (outputRegion out)) s steps (ipAccesses address selector out size) final ∧ steps.length ≤ 113 ∧ steps = ipPath (mappedBytes (p.view s) address 8) ∧
      Moment p s (outputRegion out) (sitePC base (location 23)) final ∧
      ArgumentReg.x10.read final = some out ∧ ArgumentReg.x11.read final = some address ∧
      ArgumentReg.x12.read final = some (out + 9#64 + BitVec.ofNat 64 size) ∧
      ArgumentReg.x17.read final = some select ∧ final.mem = ipMemory p s address out := by
  let family := mappedBytes (p.view s) address 8
  let size := ipSize family
  let n := size - 1
  have cases := ip_size_cases family
  have positive : n + 1 = size := by omega
  have bound : n < 16 := by omega
  obtain ⟨initial, setupSites, runA, countA, setupPath, stateA, outA, addrA, dstA, srcA, counter, selectorA, memA⟩ :=
    prepare_ip entry
  have inBounds : ∀ i < n + 1, ∃ r ∈ inputRegions address selector,
      Span r (address + 16#64 + BitVec.ofNat 64 i) 1 := by
    intro i hi
    refine ⟨⟨address, 32⟩, by simp [inputRegions], ?_⟩
    rw [show 16#64 = BitVec.ofNat 64 16 from rfl, address_offset]
    exact region_span entry.addressValid (by omega)
  have outBounds : ∀ i < n + 1, (outputRegion out).Contains (out + 9#64 + BitVec.ofNat 64 i) := by
    intro i hi
    rw [show 9#64 = BitVec.ofNat 64 9 from rfl, address_offset]
    exact in_region entry.outputValid (by omega)
  have countReg : initial.regs.get? .x15 = some (BitVec.ofNat 64 (n+1)) := by
    rw [positive]
    exact counter
  obtain ⟨final, loop, runB, countB, copyPath, frameB, pcB, _, dstB, _, memB, outB, addrB, selectorB⟩ :=
    copy_loop entry.invocation stateA.1 stateA.2 srcA dstA n bound countReg inBounds outBounds
  refine ⟨final, setupSites ++ loop, by simpa only [positive, ipAccesses] using runA.append runB, ?_, ?_, ⟨frameB, pcB⟩,
    outB.trans outA, addrB.trans addrA, ?_, selectorB.trans selectorA, ?_⟩
  · rw [List.length_append, countB]
    omega
  · rw [setupPath, copyPath, positive]
    rfl
  · rw [positive] at dstB
    exact dstB
  · unfold ipMemory
    rw [positive] at memB
    exact memB.trans (copyData_eq p s _ _ size _ _ memA)

def transportSize (selector : Address) : Nat := if selector = 0 then 1 else 2

def suffixSize (selector : Address) : Nat := if selector = 0 then 0 else 2

def addTransport (p : Placement) (selector cursor : Address) (t : Machine) : Machine :=
  if selector = 0 then patchByte t (p.physical cursor) 6 else
    patchByte (patchByte t (p.physical cursor) 145) (p.physical (cursor + 1#64)) 2

def addPort (p : Placement) (port cursor : Address) (t : Machine) : Machine :=
  patchByte (patchByte t (p.physical cursor) ((port >>> 8).truncate 8))
    (p.physical (cursor + 1#64)) (port.truncate 8)

def addSuffix (p : Placement) (selector cursor : Address) (t : Machine) : Machine :=
  if selector = 0 then t else
    patchByte (patchByte t (p.physical cursor) 205) (p.physical (cursor + 1#64)) 3

def transportPath (select : Address) : List Site :=
  instructionsAt [23] ++ (if select = 0 then instructionsAt [24, 25, 26, 27]
    else instructionsAt [28, 29, 30, 31, 32])

def quicPath (select : Address) : List Site :=
  instructionsAt (if select = 0 then [38] else [38, 39, 40, 41, 42, 43])

def networkPath (select : Address) : List Site :=
  transportPath select ++ (instructionsAt [33, 34, 35, 36, 37] ++ quicPath select)

def callPath (family select : Address) : List Site :=
  ipPath family ++ (networkPath select ++ (instructionsAt [44, 45, 46] ++ instructionsAt [47, 48]))

private def transportAccesses (cursor select : Address) : List DataAccess :=
  if select = 0 then [⟨cursor, 1, true⟩] else pairWrites cursor

private def suffixAccesses (cursor select : Address) : List DataAccess :=
  if select = 0 then [] else pairWrites cursor

private theorem run_transport {p : Placement} {s t : Machine} {base cursor select : Address}
    {inputs : List Region} {output : Region} (call : Invocation p s base inputs output)
    (moment : Moment p s output (sitePC base (location 23)) t)
    (selectReg : ArgumentReg.x17.read t = some select) (curReg : ArgumentReg.x12.read t = some cursor)
    (inside : output.Contains cursor) (nextInside : output.Contains (cursor+1#64)) :
    ∃ final steps, ObservedReplay base (PeerSafe p base inputs output) t steps (transportAccesses cursor select) final ∧ steps.length ≤ 6 ∧ steps = transportPath select ∧
      Moment p s output (sitePC base (location 33)) final ∧
      ArgumentReg.x12.read final = some (cursor + BitVec.ofNat 64 (transportSize select)) ∧
      final.mem = (addTransport p select cursor t).mem ∧ Preserves t final [.x14, .x12] := by
  obtain ⟨_, runA, stateA, memA, keepA⟩ := choose_transport call moment selectReg
  have cursorA := preserve_at keepA .x12 (by simp) curReg
  by_cases h : select = 0
  · rw [if_pos h] at stateA
    obtain ⟨_, runB, stateB, cursorB, memB, keepB⟩ := transport_tcp call stateA cursorA inside
    refine ⟨_, _, by simpa only [transportAccesses, if_pos h] using runA.append runB, by decide, ?_, stateB, ?_, memB.trans ?_, keepA.trans keepB⟩
    · rw [transportPath, if_pos h]
    · simpa only [transportSize, if_pos h] using cursorB
    · rw [memA, addTransport, if_pos h]
      rfl
  · rw [if_neg h] at stateA
    obtain ⟨_, runB, stateB, cursorB, memB, keepB⟩ := transport_udp call stateA cursorA inside nextInside
    refine ⟨_, _, (by simpa only [transportAccesses, if_neg h] using runA.append runB), by decide, ?_, stateB, ?_, memB.trans ?_, keepA.trans keepB⟩
    · rw [transportPath, if_neg h]
    · simpa only [transportSize, if_neg h] using cursorB
    · rw [memA, addTransport, if_neg h]
      rfl

private theorem emit_quic_normalized {p : Placement} {s t : Machine} {base cursor select : Address}
    {inputs : List Region} {output : Region} (call : Invocation p s base inputs output)
    (moment : Moment p s output (sitePC base (location 38)) t)
    (selectReg : ArgumentReg.x17.read t = some select) (curReg : ArgumentReg.x12.read t = some cursor)
    (inside : output.Contains cursor) (nextInside : output.Contains (cursor+1#64)) :
    ∃ final steps, ObservedReplay base (PeerSafe p base inputs output) t steps (suffixAccesses cursor select) final ∧ steps.length ≤ 6 ∧ steps = quicPath select ∧
      Moment p s output (sitePC base (location 44)) final ∧
      ArgumentReg.x12.read final = some (cursor + BitVec.ofNat 64 (suffixSize select)) ∧
      final.mem = (addSuffix p select cursor t).mem ∧ Preserves t final [.x14, .x12] := by
  obtain ⟨_, run, state, next, mem, keep⟩ := emit_quic call moment selectReg curReg inside nextInside
  by_cases h : select = 0
  · refine ⟨_, _, run, ?_, rfl, state, ?_, ?_, keep⟩
    · rw [if_pos h]
      decide
    · rw [if_pos h] at next
      simpa only [suffixSize, if_pos h, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using next
    · rw [addSuffix, if_pos h]
      rwa [if_pos h] at mem
  · refine ⟨_, _, run, ?_, rfl, state, ?_, ?_, keep⟩
    · rw [if_neg h]
      decide
    · rw [if_neg h] at next
      simpa only [suffixSize, if_neg h] using next
    · rw [addSuffix, if_neg h]
      rw [if_neg h] at mem
      exact mem

def transportOffset (family : Address) : Nat := 9 + ipSize family

def portOffset (family select : Address) : Nat := transportOffset family + transportSize select

def suffixOffset (family select : Address) : Nat := portOffset family select + 2

def endOffset (family select : Address) : Nat := suffixOffset family select + suffixSize select

private theorem output_offsets (family select : Address) :
    transportOffset family + 1 < 32 ∧ portOffset family select + 1 < 32 ∧ suffixOffset family select + 1 < 32 := by
  rcases ip_size_cases family with h | h <;>
    by_cases tcp : select = 0 <;>
    simp only [suffixOffset, portOffset, transportOffset, h, transportSize, tcp, if_pos] <;> decide

def networkMemory (p : Placement) (s : Machine) (address selector out : Address) (initial : Machine) : Machine :=
  let family := mappedBytes (p.view s) address 8
  let select := mappedBytes (p.view s) selector 8
  let port := mappedBytes (p.view s) (address + 8#64) 8
  let transport := addTransport p select (out + BitVec.ofNat 64 (transportOffset family)) initial
  let withPort := addPort p port (out + BitVec.ofNat 64 (portOffset family select)) transport
  addSuffix p select (out + BitVec.ofNat 64 (suffixOffset family select)) withPort

private def networkAccesses (address out family select : Address) : List DataAccess :=
  let cursor := out + BitVec.ofNat 64 (transportOffset family)
  let portCursor := out + BitVec.ofNat 64 (portOffset family select)
  let suffixCursor := out + BitVec.ofNat 64 (suffixOffset family select)
  transportAccesses cursor select ++
    ((⟨address + 8#64, 8, false⟩ :: pairWrites portCursor) ++ suffixAccesses suffixCursor select)

def callAccesses (address selector out family select : Address) : List DataAccess :=
  ipAccesses address selector out (ipSize family) ++
    (networkAccesses address out family select ++ [⟨out, 8, true⟩])

private theorem run_network {p : Placement} {s t : Machine} {base address selector out returnTo : Address}
    (entry : Entry p s base address selector out returnTo)
    (moment : Moment p s (outputRegion out) (sitePC base (location 23)) t)
    (outReg : ArgumentReg.x10.read t = some out) (addrReg : ArgumentReg.x11.read t = some address)
    (curReg : ArgumentReg.x12.read t = some (out + BitVec.ofNat 64 (transportOffset (mappedBytes (p.view s) address 8))))
    (selReg : ArgumentReg.x17.read t = some (mappedBytes (p.view s) selector 8)) :
    let family := mappedBytes (p.view s) address 8
    let select := mappedBytes (p.view s) selector 8
    ∃ final steps, ObservedReplay base (PeerSafe p base (inputRegions address selector) (outputRegion out)) t steps (networkAccesses address out family select) final ∧ steps.length ≤ 17 ∧ steps = networkPath select ∧
      Moment p s (outputRegion out) (sitePC base (location 44)) final ∧
      ArgumentReg.x10.read final = some out ∧ ArgumentReg.x12.read final = some (out + BitVec.ofNat 64 (endOffset family select)) ∧
      final.mem = (networkMemory p s address selector out t).mem := by
  let family := mappedBytes (p.view s) address 8
  let select := mappedBytes (p.view s) selector 8
  let cursor := out + BitVec.ofNat 64 (transportOffset family)
  let portCursor := out + BitVec.ofNat 64 (portOffset family select)
  let suffixCursor := out + BitVec.ofNat 64 (suffixOffset family select)
  have call := entry.invocation
  obtain ⟨transportBound, portBound, suffixBound⟩ := output_offsets family select
  have contained (i : Nat) (bound : i + 1 < 32) : (outputRegion out).Contains (out + BitVec.ofNat 64 i) ∧
      (outputRegion out).Contains (out + BitVec.ofNat 64 i + 1#64) := by
    refine ⟨in_region entry.outputValid (by omega), ?_⟩
    rw [show 1#64 = BitVec.ofNat 64 1 from rfl, address_offset]
    exact in_region entry.outputValid bound
  obtain ⟨afterTransport, transportSteps, runA, countA, pathA, stateA, cursorA, memA, keepA⟩ :=
    run_transport call moment selReg curReg (contained _ transportBound).1 (contained _ transportBound).2
  have curA : ArgumentReg.x12.read afterTransport = some portCursor := by
    change ArgumentReg.x12.read _ = some (out + BitVec.ofNat 64 (transportOffset family + transportSize select))
    rw [← address_offset]
    exact cursorA
  have spanPort : ∃ r ∈ inputRegions address selector, Span r (address + 8#64) 8 :=
    ⟨⟨address, 32⟩, by simp [inputRegions], region_span entry.addressValid (i := 8) (by decide)⟩
  obtain ⟨afterPort, runB, stateB, cursorB, memB, keepB⟩ := emit_port call stateA
    (preserve_at keepA .x11 (by simp) addrReg) curA spanPort (aligned_word_offset _ entry.addressAligned 8 (by decide))
    (contained _ portBound).1 (contained _ portBound).2
  have curB : ArgumentReg.x12.read afterPort = some suffixCursor := by
    change ArgumentReg.x12.read _ = some (out + BitVec.ofNat 64 (portOffset family select + 2))
    rw [← address_offset]
    exact cursorB
  obtain ⟨_, suffixSteps, runC, countC, pathC, stateC, cursorC, memC, keepC⟩ := emit_quic_normalized call stateB
    (preserve_at keepB .x17 (by simp) (preserve_at keepA .x17 (by simp) selReg)) curB
    (contained _ suffixBound).1 (contained _ suffixBound).2
  refine ⟨_, _, runA.append (runB.append runC), ?_, ?_, stateC,
    preserve_at keepC .x10 (by simp) (preserve_at keepB .x10 (by simp) (preserve_at keepA .x10 (by simp) outReg)), ?_, ?_⟩
  · simp only [List.length_append, show (instructionsAt [33, 34, 35, 36, 37]).length = 5 from rfl]
    omega
  · rw [pathA, pathC]
    rfl
  · change ArgumentReg.x12.read _ = some (out + BitVec.ofNat 64 (suffixOffset family select + suffixSize select))
    rw [← address_offset]
    exact cursorC
  · rw [memC]
    change (addSuffix p select suffixCursor afterPort).mem = _
    have samePort : afterPort.mem =
        (addPort p (mappedBytes (p.view s) (address + 8#64) 8) portCursor
          (addTransport p select cursor t)).mem := by
      rw [memB, memA]
      rfl
    by_cases h : select = 0
    · change (addSuffix p select suffixCursor afterPort).mem =
        (addSuffix p select suffixCursor (addPort p (mappedBytes (p.view s) (address + 8#64) 8)
          portCursor (addTransport p select cursor t))).mem
      rw [addSuffix, if_pos h, addSuffix, if_pos h]
      exact samePort
    · change (addSuffix p select suffixCursor afterPort).mem =
        (addSuffix p select suffixCursor (addPort p (mappedBytes (p.view s) (address + 8#64) 8)
          portCursor (addTransport p select cursor t))).mem
      rw [addSuffix, if_neg h, addSuffix, if_neg h]
      change (afterPort.mem.insert _ _).insert _ _ = _
      rw [samePort]
      rfl

private theorem networkMemory_congr (p : Placement) (s : Machine) (address selector out : Address)
    (t u : Machine) (same : t.mem = u.mem) :
    (networkMemory p s address selector out t).mem = (networkMemory p s address selector out u).mem := by
  unfold networkMemory addSuffix addPort addTransport
  dsimp only
  by_cases h : mappedBytes (p.view s) selector 8 = (0 : Address)
  · simp only [if_pos h, patchByte, same]
  · simp only [if_neg h, patchByte, same]

def observationMemory (p : Placement) (s : Machine) (address selector out : Address) :=
  let family := mappedBytes (p.view s) address 8
  let select := mappedBytes (p.view s) selector 8
  let initial := {s with mem := ipMemory p s address out}
  let network := networkMemory p s address selector out initial
  (patchWord network (p.physical out) (BitVec.ofNat 64 (endOffset family select - 8))).mem

inductive FirstReturn (base stop : Address) : Machine → List Site → Machine → Prop
  | done (s : Machine) (returned : s.regs.get? .PC = some stop) : FirstReturn base stop s [] s
  | next {before after final : Machine} {tail : List Site} (site : Site) (notReturned : before.regs.get? .PC ≠ some stop)
      (inImage : site ∈ sites) (atPC : before.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
      (fetched : (LeanRV64D.Functions.fetch ()).run before = .ok (fetchResult site.encoding) before)
      (decoded : site.encoding.decode.run before = .ok site.instr before)
      (retired : (retireDecoded site.encoding.width site.instr).run before = .ok true after)
      (rest : FirstReturn base stop after tail final) : FirstReturn base stop before (site :: tail) final

theorem Replay.first_return {base stop : Address} {s t : Machine} {steps : List Site}
    (run : Replay base s steps t) (returned : t.regs.get? .PC = some stop)
    (outside : ∀ site ∈ sites, base + BitVec.ofNat 64 site.offset ≠ stop) :
    FirstReturn base stop s steps t := by
  induction run with
  | done s => exact FirstReturn.done s returned
  | next site inImage atPC fetched decoded retired _ ih =>
    apply FirstReturn.next site _ inImage atPC fetched decoded retired (ih returned)
    rw [atPC]
    exact fun eq => outside site inImage (Option.some.inj eq)

theorem actual_observed_replay {p : Placement} {s : Machine} {base address selector out returnTo : Address}
    (entry : Entry p s base address selector out returnTo) :
    ∃ final steps, ObservedReplay base (PeerSafe p base (inputRegions address selector) (outputRegion out)) s steps (callAccesses address selector out (mappedBytes (p.view s) address 8) (mappedBytes (p.view s) selector 8)) final ∧
      steps.length ≤ 135 ∧
      steps = callPath (mappedBytes (p.view s) address 8) (mappedBytes (p.view s) selector 8) ∧ Frame p (outputRegion out) s final ∧ final.regs.get? .PC = some returnTo ∧
      ArgumentReg.x10.read final = some 0 ∧ final.mem = observationMemory p s address selector out := by
  obtain ⟨ip, ipSteps, runA, countA, pathA, stateA, outA, addrA, curA, selA, memA⟩ := run_ip entry
  have cursorA : ArgumentReg.x12.read ip = some (out + BitVec.ofNat 64 (transportOffset (mappedBytes (p.view s) address 8))) := by
    unfold transportOffset
    rw [← address_offset]
    exact curA
  obtain ⟨network, networkSteps, runB, countB, pathB, stateB, outB, curB, memB⟩ :=
    run_network entry stateA outA addrA cursorA selA
  have span : Span (outputRegion out) out 8 := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      region_span entry.outputValid (i := 0) (width := 8) (by decide)
  obtain ⟨written, runC, stateC, memC⟩ := write_length entry.invocation stateB outB curB span entry.outputAligned
  obtain ⟨final, runD, stateD, zeroD, memD⟩ := emit_return entry.invocation stateC entry.link entry.returnAligned
  refine ⟨final, _, by simpa only [List.append_nil, callAccesses] using runA.append (runB.append (runC.append runD)),
    ?_, ?_, stateD.1, stateD.2, zeroD, memD.trans (memC.trans ?_)⟩
  · simp only [List.length_append, show (instructionsAt [44, 45, 46]).length = 3 from rfl,
      show (instructionsAt [47, 48]).length = 2 from rfl]
    omega
  · rw [pathA, pathB]
    rfl
  · unfold observationMemory
    have cancel (a b : Address) : a + b - a = b := by
      rw [BitVec.add_comm a b, BitVec.add_sub_cancel]
    rw [cancel]
    have eq (family select : Address) : BitVec.ofNat 64 (endOffset family select) - 8#64 =
        BitVec.ofNat 64 (endOffset family select - 8) := by
      rcases ip_size_cases family with h | h <;> by_cases tcp : select = 0 <;>
        simp only [endOffset, suffixOffset, portOffset, transportOffset, h, transportSize, suffixSize, tcp, if_pos] <;> decide
    rw [eq]
    apply Libp2p.VarintPut.RISCV64.patchWord_mem_congr
    exact memB.trans (networkMemory_congr p s address selector out _ _ memA)

theorem actual_closed_replay {p : Placement} {s : Machine} {base address selector out returnTo : Address}
    (entry : Entry p s base address selector out returnTo) :
    ∃ final steps, ClosedReplay base (PeerSafe p base (inputRegions address selector) (outputRegion out)) s steps final ∧
      steps.length ≤ 135 ∧
      steps = callPath (mappedBytes (p.view s) address 8) (mappedBytes (p.view s) selector 8) ∧
      Frame p (outputRegion out) s final ∧ final.regs.get? .PC = some returnTo ∧
      ArgumentReg.x10.read final = some 0 ∧ final.mem = observationMemory p s address selector out := by
  obtain ⟨final, steps, run, result⟩ := actual_observed_replay entry
  exact ⟨final, steps, run.closed, result⟩

theorem actual_first_return {p : Placement} {s : Machine} {base address selector out returnTo : Address}
    (entry : Entry p s base address selector out returnTo) :
    ∃ final steps, FirstReturn base returnTo s steps final ∧ steps.length ≤ 135 ∧
      steps = callPath (mappedBytes (p.view s) address 8) (mappedBytes (p.view s) selector 8) ∧
      Frame p (outputRegion out) s final ∧ final.regs.get? .PC = some returnTo ∧
      ArgumentReg.x10.read final = some 0 ∧ final.mem = observationMemory p s address selector out := by
  obtain ⟨final, steps, run, bound, sites, frame, returned, status, memory⟩ := actual_observed_replay entry
  exact ⟨final, steps, run.closed.serial.first_return returned entry.returnOutside, bound, sites, frame, returned, status, memory⟩

#print axioms actual_observed_replay
#print axioms actual_closed_replay

#print axioms actual_first_return

#print axioms run_network

#print axioms run_transport
#print axioms emit_quic_normalized

#print axioms run_ip

#print axioms prepare_ip

#print axioms write_length
#print axioms emit_return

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
