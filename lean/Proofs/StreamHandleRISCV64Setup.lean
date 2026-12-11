import Proofs.StreamHandleRISCV64Locality

noncomputable section

namespace Libp2p.StreamHandle.RISCV64

set_option linter.unusedSimpArgs false

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open MplexHeader.RISCV64 (Outside)
open VarintLength.RISCV64 (patchWord)

variable [placement : Placement]

inductive Prefix (c : Call) (p : Mapping) : List (Fin 16) → Machine → Machine → Prop
  | nil (s : Machine) : Prefix c p [] s s
  | cons : ClosedStep c p i s t → Prefix c p is t u → Prefix c p (i :: is) s u

theorem Prefix.append {c : Call} {p : Mapping} {is js : List (Fin 16)} {s t u : Machine}
    (before : Prefix c p is s t) (after : Prefix c p js t u) : Prefix c p (is ++ js) s u := by
  induction before with
  | nil => exact after
  | cons edge _ ih => exact .cons edge (ih after)

theorem pc_next (base : Address) (i j : Fin 16) (eq : sequential 0 i = sitePC 0 j) :
    sequential base i = sitePC base j := by
  change (base + BitVec.ofNat 64 (siteAt i).offset) + BitVec.ofNat 64 (siteAt i).encoding.width =
    base + BitVec.ofNat 64 (siteAt j).offset
  change (0#64 + BitVec.ofNat 64 (siteAt i).offset) + BitVec.ofNat 64 (siteAt i).encoding.width =
    0#64 + BitVec.ofNat 64 (siteAt j).offset at eq
  rw [BitVec.zero_add, BitVec.zero_add] at eq
  rw [BitVec.add_assoc, eq]

structure Active (c : Call) (p : Mapping) (s t : Machine) (i : Fin 16) : Prop where
  stable : Stable p s t
  loaded : Loaded c p t
  pc : t.regs.get? .PC = some (sitePC c.base i)
  stack : t.regs.get? .x2 = some c.descriptor

theorem Active.ready {c : Call} {p : Mapping} {s t : Machine} {i : Fin 16}
    (b : Boundary c p s) (a : Active c p s t i) : FetchContext (p.view t) t c.base i :=
  b.ready a.stable a.loaded i a.pc

theorem Active.register {c : Call} {p : Mapping} {s t : Machine} {i j : Fin 16}
    (a : Active c p s t i) (reg : Register) (word : RegisterType reg)
    (allow : volatile reg = true) (notSp : .x2 ≠ reg) (next : sequential 0 i = sitePC 0 j) :
    Active c p s (advanceRegister c.base i t reg word) j := by
  refine ⟨advance_stable a.stable _ _ reg word allow, a.loaded.memory rfl, ?_, ?_⟩
  · exact (read_put _ _ _).trans (congrArg some (pc_next _ _ _ next))
  · rw [advanceRegister, read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ notSp,
      prepare_read (by decide)]
    exact a.stack

theorem Active.write {c : Call} {p : Mapping} {s t : Machine} {i j : Fin 16}
    (b : Boundary c p s) (a : Active c p s t i) (which : Slot)
    (src : regidx) (imm : BitVec 12) (word : Address)
    (inst : (siteAt i).scalar = .STORE (imm, src, r 2, 8))
    (carrier : ∀ m, m.regs = (prepare c.base i t).regs → (rX_bits src).run m = .ok word m)
    (address : c.descriptor + imm.signExtend 64 = c.slot which)
    (obs : observed c.base i t = wrapperEvent c i)
    (next : sequential 0 i = sitePC 0 j) :
    let u := storeAdvanced p c.base i t (c.slot which) word
    ClosedStep c p i t u ∧ Active c p s u j ∧ Outside p t u [c.frame, c.out] := by
  obtain ⟨_, stable, loaded⟩ := b.store a.stable a.loaded i a.pc src imm word (c.slot which) inst (carrier _ rfl)
    a.stack address (c.slotWord which) (c.slotAligned b.stackAligned which)
  have closed := b.closeStore a.stable a.loaded i a.pc src imm word (c.slot which) (c.slotWord which)
    inst carrier a.stack address (c.slotAligned b.stackAligned which) obs
  refine ⟨closed, ⟨stable, loaded, ?_, ?_⟩, b.frameWrite (c.slotWord which) i word⟩
  · exact (read_put _ _ _).trans (congrArg some (pc_next _ _ _ next))
  · change (put (prepare c.base i t) .PC (sequential c.base i)).regs.get? .x2 = _
    rw [read_put_other _ _ _ _ (by decide), prepare_read (by decide)]
    exact a.stack

theorem Active.load {c : Call} {p : Mapping} {s t : Machine} {i j : Fin 16}
    (b : Boundary c p s) (a : Active c p s t i)
    (src dst : regidx) (reg : Register) (castWord : Address → RegisterType reg)
    (imm : BitVec 12) (pointer address value : Address)
    (index : (siteAt i).scalar = .LOAD (imm, src, dst, false, 8))
    (carrier : ∀ m, m.regs = (prepare c.base i t).regs → (rX_bits src).run m = .ok pointer m)
    (allowed : c.readable address) (effective : pointer + imm.signExtend 64 = address)
    (alignment : address.toNat % 8 = 0)
    (actual : mappedBytes (p.view t) address 8 = value)
    (loan : ∃ region ∈ c.loans, Span region address 8)
    (write : ∀ m word, (wX_bits dst word).run m = .ok () (put m reg (castWord word)))
    (notNext : .nextPC ≠ reg) (notSp : .x2 ≠ reg) (volatileReg : volatile reg = true)
    (obs : observed c.base i t = wrapperEvent c i)
    (next : sequential 0 i = sitePC 0 j) :
    let u := advanceRegister c.base i t reg (castWord value)
    ClosedStep c p i t u ∧ Active c p s u j := by
  have ran := b.closeLoad a.stable a.loaded i a.pc src dst reg castWord imm pointer address value index carrier
    allowed effective alignment actual loan write notNext volatileReg obs
  exact ⟨ran, a.register reg _ volatileReg notSp next⟩

theorem advance_known (base : Address) (i : Fin 16) (s : Machine) (reg : Register)
    (v : RegisterType reg) (apart : reg ≠ .PC) :
    (advanceRegister base i s reg v).regs.get? reg = some v := by
  rw [advanceRegister, read_put_other _ _ _ _ apart]
  exact read_put _ _ _

theorem advance_other (base : Address) (i : Fin 16) (s : Machine) (reg other : Register)
    (v : RegisterType reg) (pc : other ≠ .PC) (next : other ≠ .nextPC) (changed : other ≠ reg) :
    (advanceRegister base i s reg v).regs.get? other = s.regs.get? other := by
  rw [advanceRegister, read_put_other _ _ _ _ pc, read_put_other _ _ _ _ changed]
  exact prepare_read next

theorem store_other (p : Mapping) (base : Address) (i : Fin 16) (s : Machine)
    (a word : Address) (reg : Register) (pc : reg ≠ .PC) (next : reg ≠ .nextPC) :
    (storeAdvanced p base i s a word).regs.get? reg = s.regs.get? reg := by
  rw [storeAdvanced, read_put_other _ _ _ _ pc]
  change (prepare base i s).regs.get? reg = _
  exact prepare_read next

theorem initial {c : Call} {p : Mapping} {s : Machine} (b : Boundary c p s) (loaded : Loaded c p s) :
    let t := advanceRegister c.base 0 s .x2 c.descriptor
    ClosedStep c p 0 s t ∧ Active c p s t 1 := by
  have atStart : s.regs.get? .PC = some (sitePC c.base 0) := by
    change s.regs.get? .PC = some (c.base + 0#64)
    rw [BitVec.add_zero]
    exact b.pc
  have edge := b.closeRegister (Stable.refl p s) loaded 0 atStart .x2 c.descriptor rfl
    (fun _ regs _ start => stack_enter start (by rw [regs]; exact b.stackPtr))
  refine ⟨edge,
    ⟨advance_stable (Stable.refl p s) _ 0 .x2 _ rfl, loaded.memory rfl, ?_, ?_⟩⟩
  · exact (read_put _ _ _).trans (congrArg some (pc_next _ 0 1 rfl))
  · change (put (put (prepare c.base 0 s) .x2 c.descriptor) .PC (sequential c.base 0)).regs.get? .x2 = _
    rw [read_put_other _ _ _ _ (by decide)]
    exact read_put _ _ _

structure PreliminaryWords (c : Call) (p : Mapping) (s : Machine) : Prop where
  offset : mappedBytes (p.view s) (c.slot 0) 8 = inputOffset c.pick
  table : mappedBytes (p.view s) (c.slot 1) 8 = BitVec.ofNat 64 c.pick.table.start
  link : mappedBytes (p.view s) (c.slot 3) 8 = c.caller

structure SetupWords (c : Call) (p : Mapping) (s : Machine) : Prop where
  offset : mappedBytes (p.view s) (c.slot 0) 8 = inputOffset c.pick
  table : mappedBytes (p.view s) (c.slot 1) 8 = BitVec.ofNat 64 c.pick.table.start
  scale : mappedBytes (p.view s) (c.slot 2) 8 = 0x1d37a6f4e#64
  link : mappedBytes (p.view s) (c.slot 3) 8 = c.caller

private theorem first_stage {c : Call} {p : Mapping} {s : Machine}
    (b : Boundary c p s) (loaded : Loaded c p s) :
    ∃ t, Prefix c p [0] s t ∧ Active c p s t 1 ∧
      t.regs.get? .x1 = some c.caller ∧ t.regs.get? .x11 = some c.input ∧
      t.regs.get? .x10 = some c.node ∧ t.mem = s.mem := by
  let t := advanceRegister c.base 0 s .x2 c.descriptor
  obtain ⟨ran, active⟩ := initial b loaded
  refine ⟨t, .cons ran (.nil _), active, ?_, ?_, ?_, rfl⟩
  · exact (advance_other c.base 0 s .x2 .x1 c.descriptor (by decide) (by decide) (by decide)).trans b.returnPtr
  · exact (advance_other c.base 0 s .x2 .x11 c.descriptor (by decide) (by decide) (by decide)).trans b.inputPtr
  · exact (advance_other c.base 0 s .x2 .x10 c.descriptor (by decide) (by decide) (by decide)).trans b.statePtr

private theorem save_link {c : Call} {p : Mapping} {s t : Machine}
    (b : Boundary c p s) (active : Active c p s t 1) (link : t.regs.get? .x1 = some c.caller)
    (input : t.regs.get? .x11 = some c.input) (node : t.regs.get? .x10 = some c.node)
    (mem : t.mem = s.mem) :
    ∃ u, Prefix c p [1] t u ∧ Active c p s u 2 ∧
      u.regs.get? .x11 = some c.input ∧ u.regs.get? .x10 = some c.node ∧
      mappedBytes (p.view u) c.input 8 = inputOffset c.pick ∧
      mappedBytes (p.view u) (c.slot 3) 8 = c.caller ∧ Outside p t u [c.frame, c.out] := by
  let u := storeAdvanced p c.base 1 t (c.slot 3) c.caller
  obtain ⟨ran, live, outside⟩ := active.write b 3 (r 1) 24 c.caller rfl
    (fun m regs => read_x1 m _ (by rw [regs, prepare_read (by decide)]; exact link)) rfl
    (by simp only [observed, wrapperEvent, show (1 : Fin 16).val = 1 from rfl, active.stack, Option.map_some])
    (j := 2) rfl
  have same : p.view t = p.view s := by simp only [Discv5.RISCV64.LinuxRAM.Placement.view, mem]
  have word : mappedBytes (p.view u) c.input 8 = inputOffset c.pick := by
    refine (b.storeOutside c.arg b.frameInput b.argumentSpan (c.slotWord 3) 1 c.caller).trans ?_
    rw [same]
    exact b.offsetWord
  refine ⟨u, .cons ran (.nil _), live, ?_, ?_, word, b.storedSlot 3 1 c.caller, outside⟩
  · exact (store_other p c.base 1 t (c.slot 3) c.caller .x11 (by decide) (by decide)).trans input
  · exact (store_other p c.base 1 t (c.slot 3) c.caller .x10 (by decide) (by decide)).trans node

private theorem initial_offset {c : Call} {p : Mapping} {s t : Machine}
    (b : Boundary c p s) (active : Active c p s t 2) (input : t.regs.get? .x11 = some c.input)
    (node : t.regs.get? .x10 = some c.node)
    (word : mappedBytes (p.view t) c.input 8 = inputOffset c.pick)
    (link : mappedBytes (p.view t) (c.slot 3) 8 = c.caller) :
    ∃ u, Prefix c p [2,3] t u ∧ Active c p s u 4 ∧ u.regs.get? .x10 = some c.node ∧
      mappedBytes (p.view u) (c.slot 0) 8 = inputOffset c.pick ∧
      mappedBytes (p.view u) (c.slot 3) 8 = c.caller ∧ Outside p t u [c.frame, c.out] := by
  let offset := inputOffset c.pick
  let f := advanceRegister c.base 2 t .x5 offset
  obtain ⟨getOffset, fLive⟩ := active.load b (r 11) (r 5) .x5 id 0 c.input c.input offset rfl
    (fun m regs => read_x11 m _ (by rw [regs, prepare_read (by decide)]; exact input))
    (.inl rfl) (BitVec.add_zero _) b.inputAligned word ⟨c.arg, by simp [Call.loans], b.argumentSpan⟩
    write_x5 (by decide) (by decide) rfl
    (by simp only [observed, wrapperEvent, show (2 : Fin 16).val = 2 from rfl, input, Option.map_some])
    (j := 3) rfl
  let u := storeAdvanced p c.base 3 f (c.slot 0) offset
  have stackF : f.regs.get? .x2 = some c.descriptor := fLive.stack
  have offsetReg := advance_known c.base 2 t .x5 offset (by decide)
  obtain ⟨ran, live, outside⟩ := Active.write (t := f) (i := 3) (j := 4) b fLive 0 (r 5) 0 offset rfl
    (fun m regs => read_x5 m _ (by rw [regs, prepare_read (by decide)]; exact offsetReg)) rfl
    (by simp only [observed, wrapperEvent, show (3 : Fin 16).val = 3 from rfl, stackF, Option.map_some]) rfl
  have nodeF := (advance_other c.base 2 t .x5 .x10 offset (by decide) (by decide) (by decide)).trans node
  exact ⟨u, .cons getOffset (.cons ran (.nil _)), live,
    (store_other p c.base 3 f (c.slot 0) offset .x10 (by decide) (by decide)).trans nodeF,
    b.storedSlot 0 3 offset, (b.otherSlot (i := 3) (j := 0) (by decide) 3 offset).trans link,
    (Outside.same rfl).trans outside⟩

private theorem initial_table {c : Call} {p : Mapping} {s t : Machine}
    (b : Boundary c p s) (active : Active c p s t 4) (node : t.regs.get? .x10 = some c.node)
    (offset : mappedBytes (p.view t) (c.slot 0) 8 = inputOffset c.pick)
    (link : mappedBytes (p.view t) (c.slot 3) 8 = c.caller)
    (frame : Outside p s t [c.frame, c.out]) :
    ∃ u, Prefix c p [4,5] t u ∧ Active c p s u 6 ∧
      PreliminaryWords c p u ∧ Outside p t u [c.frame, c.out] ∧ u.regs.get? .x10 = some c.node := by
  let start := BitVec.ofNat 64 c.pick.table.start
  have word : mappedBytes (p.view t) (c.node + 1312#64) 8 = start :=
    (protectedWord b.tableSpan b.frameState b.outputState frame).trans b.tableWord
  let h := advanceRegister c.base 4 t .x5 start
  obtain ⟨getStart, hLive⟩ := active.load b (r 10) (r 5) .x5 id 1312 c.node (c.node + 1312#64) start rfl
    (fun m regs => read_x10 m _ (by rw [regs, prepare_read (by decide)]; exact node))
    (.inr (.inl rfl)) rfl (aligned_offset _ 1312 b.stateAligned (by decide)) word
    ⟨c.state, by simp [Call.loans], b.tableSpan⟩ write_x5 (by decide) (by decide) rfl
    (by simp only [observed, wrapperEvent, show (4 : Fin 16).val = 4 from rfl, node, Option.map_some])
    (j := 5) rfl
  have stackH : h.regs.get? .x2 = some c.descriptor := hLive.stack
  have startReg := advance_known c.base 4 t .x5 start (by decide)
  let u := storeAdvanced p c.base 5 h (c.slot 1) start
  obtain ⟨ran, live, outside⟩ := Active.write (t := h) (i := 5) (j := 6) b hLive 1 (r 5) 8 start rfl
    (fun m regs => read_x5 m _ (by rw [regs, prepare_read (by decide)]; exact startReg)) rfl
    (by simp only [observed, wrapperEvent, show (5 : Fin 16).val = 5 from rfl, stackH, Option.map_some]) rfl
  have off := (b.otherSlot (i := 0) (j := 1) (by decide) 5 start).trans offset
  have saved := (b.otherSlot (i := 3) (j := 1) (by decide) 5 start).trans link
  have here := (store_other p c.base 5 h (c.slot 1) start .x10 (by decide) (by decide)).trans
    ((advance_other c.base 4 t .x5 .x10 start (by decide) (by decide) (by decide)).trans node)
  exact ⟨u, .cons getStart (.cons ran (.nil _)), live, ⟨off, b.storedSlot 1 5 start, saved⟩,
    (Outside.same rfl).trans outside, here⟩

theorem partial_descriptor {c : Call} {p : Mapping} {s : Machine} (b : Boundary c p s)
    (loaded : Loaded c p s) :
    ∃ t, Prefix c p [0,1,2,3,4,5] s t ∧ Active c p s t 6 ∧
      PreliminaryWords c p t ∧ Outside p s t [c.frame, c.out] ∧ t.regs.get? .x10 = some c.node := by
  obtain ⟨a, one, aLive, link, input, node, memory⟩ := first_stage b loaded
  obtain ⟨d, two, dLive, dInput, dNode, argWord, linkWord, frameD⟩ := save_link b aLive link input node memory
  obtain ⟨g, three, gLive, gNode, offsetG, linkG, frameG⟩ := initial_offset b dLive dInput dNode argWord linkWord
  have before := ((Outside.same memory).trans frameD).trans frameG
  obtain ⟨t, four, live, words, outside, nodeT⟩ := initial_table b gLive gNode offsetG linkG before
  exact ⟨t, one.append (two.append (three.append four)), live, words, before.trans outside, nodeT⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem complete_descriptor {c : Call} {p : Mapping} {s k : Machine}
    (b : Boundary c p s) (kLive : Active c p s k 6)
    (prelim : PreliminaryWords c p k) (knode : k.regs.get? .x10 = some c.node) :
    ∃ t, Prefix c p [6,7,8,9,10] k t ∧ Active c p s t 11 ∧
      SetupWords c p t ∧ Outside p k t [c.frame, c.out] ∧ t.regs.get? .x10 = some c.node := by
  let scale := 0x1d37a6f4e#64
  let l := advanceRegister c.base 6 k .x5 0x1d3000#64
  have loadHi := b.closeRegister kLive.stable kLive.loaded 6 kLive.pc .x5 0x1d3000#64 rfl
    (fun _ _ _ ready => materialize_hi ready)
  have lLive := kLive.register .x5 0x1d3000#64 rfl (by decide) (j := 7) rfl
  have hiReg : l.regs.get? .x5 = some 0x1d3000#64 :=
    advance_known c.base 6 k .x5 0x1d3000#64 (by decide)
  let m := advanceRegister c.base 7 l .x5 0x1d37a7#64
  have addLower := b.closeRegister lLive.stable lLive.loaded 7 lLive.pc .x5 0x1d37a7#64 rfl
    (fun _ regs _ ready => materialize_minus39 ready (by rw [regs]; exact hiReg))
  have mLive := lLive.register .x5 0x1d37a7#64 rfl (by decide) (j := 8) rfl
  have lowReg : m.regs.get? .x5 = some 0x1d37a7#64 :=
    advance_known c.base 7 l .x5 0x1d37a7#64 (by decide)
  let n := advanceRegister c.base 8 m .x5 (0x1d37a7#64 <<< (12 : Nat))
  have shift := b.closeRegister mLive.stable mLive.loaded 8 mLive.pc .x5 (0x1d37a7#64 <<< (12 : Nat)) rfl
    (fun _ regs _ ready => materialize_shift ready (by rw [regs]; exact lowReg))
  have nLive := mLive.register .x5 (0x1d37a7#64 <<< (12 : Nat)) rfl (by decide) (j := 9) rfl
  have shiftReg : n.regs.get? .x5 = some (0x1d37a7#64 <<< (12 : Nat)) :=
    advance_known c.base 8 m .x5 (0x1d37a7#64 <<< (12 : Nat)) (by decide)
  let v := advanceRegister c.base 9 n .x5 scale
  have sub := b.closeRegister nLive.stable nLive.loaded 9 nLive.pc .x5 scale rfl
    (fun _ regs _ ready => materialize_minus78 ready (by rw [regs]; exact shiftReg))
  have vLive := nLive.register .x5 scale rfl (by decide) (j := 10) rfl
  have scaleReg : v.regs.get? .x5 = some scale :=
    advance_known c.base 9 n .x5 scale (by decide)
  let u := storeAdvanced p c.base 10 v (c.slot 2) scale
  obtain ⟨saveScale, uLive, frameU⟩ := vLive.write b 2 (r 5) 16 scale rfl
    (fun m regs => read_x5 m _ (by rw [regs, prepare_read (by decide)]; exact scaleReg)) rfl
    (by simp only [observed, wrapperEvent, show (10 : Fin 16).val = 10 from rfl, vLive.stack, Option.map_some]) (j := 11) rfl
  have wordScale : mappedBytes (p.view u) (c.slot 2) 8 = scale := b.storedSlot 2 10 scale
  have offsetU : mappedBytes (p.view u) (c.slot 0) 8 = inputOffset c.pick :=
    (b.otherSlot (i := 0) (j := 2) (by decide) 10 scale).trans prelim.offset
  have tableU : mappedBytes (p.view u) (c.slot 1) 8 = BitVec.ofNat 64 c.pick.table.start :=
    (b.otherSlot (i := 1) (j := 2) (by decide) 10 scale).trans prelim.table
  have linkU : mappedBytes (p.view u) (c.slot 3) 8 = c.caller :=
    (b.otherSlot (i := 3) (j := 2) (by decide) 10 scale).trans prelim.link
  have uNode : u.regs.get? .x10 = some c.node := by
    rw [show u = storeAdvanced p c.base 10 v (c.slot 2) scale from rfl,
      store_other p c.base 10 v (c.slot 2) scale .x10 (by decide) (by decide)]
    exact (advance_other c.base 9 n .x5 .x10 scale (by decide) (by decide) (by decide)).trans
      ((advance_other c.base 8 m .x5 .x10 _ (by decide) (by decide) (by decide)).trans
      ((advance_other c.base 7 l .x5 .x10 _ (by decide) (by decide) (by decide)).trans
      ((advance_other c.base 6 k .x5 .x10 _ (by decide) (by decide) (by decide)).trans knode)))
  exact ⟨u, .cons loadHi <| .cons addLower <| .cons shift <| .cons sub <| .cons saveScale <| .nil _,
    uLive, ⟨offsetU, tableU, wordScale, linkU⟩, (Outside.same rfl).trans frameU, uNode⟩

theorem make_descriptor {c : Call} {p : Mapping} {s : Machine} (b : Boundary c p s)
    (loaded : Loaded c p s) :
    ∃ t, Prefix c p [0,1,2,3,4,5,6,7,8,9,10] s t ∧ Active c p s t 11 ∧
      SetupWords c p t ∧ Outside p s t [c.frame, c.out] ∧ t.regs.get? .x10 = some c.node := by
  obtain ⟨k, prefix1, active1, words1, outside1, node1⟩ := partial_descriptor b loaded
  obtain ⟨t, prefix2, active2, words2, outside2, node2⟩ := complete_descriptor b active1 words1 node1
  exact ⟨t, prefix1.append prefix2, active2, words2, outside1.trans outside2, node2⟩

end Libp2p.StreamHandle.RISCV64
