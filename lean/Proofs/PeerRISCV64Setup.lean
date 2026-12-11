import Proofs.PeerRISCV64Locality

noncomputable section

namespace Libp2p.Peer.RISCV64

set_option linter.unusedSimpArgs false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open ConnHandle.RISCV64 (read_x1 read_x2 read_x5 read_x10 read_x11 write_x5 write_x11)
open ShellSize.RISCV64 (execute_add execute_addi)
open MplexHeader.RISCV64 (Outside)
open VarintLength.RISCV64 (patchWord)

variable [placement : Placement]

inductive Prefix (c : Call) (p : Mapping) : List (Fin 28) → Machine → Machine → Prop
  | nil (s : Machine) : Prefix c p [] s s
  | cons : ClosedStep c p i s t → Prefix c p is t u → Prefix c p (i :: is) s u

theorem Prefix.append {c : Call} {p : Mapping} {is js : List (Fin 28)} {s t u : Machine}
    (before : Prefix c p is s t) (after : Prefix c p js t u) : Prefix c p (is ++ js) s u := by
  induction before with
  | nil => exact after
  | cons edge _ ih => exact .cons edge (ih after)

theorem pc_next (base : Address) (i j : Fin 28) (eq : sequential 0 i = sitePC 0 j) :
    sequential base i = sitePC base j := by
  change (base + BitVec.ofNat 64 (siteAt i).offset) + BitVec.ofNat 64 (siteAt i).encoding.width =
    base + BitVec.ofNat 64 (siteAt j).offset
  change (0#64 + BitVec.ofNat 64 (siteAt i).offset) + BitVec.ofNat 64 (siteAt i).encoding.width =
    0#64 + BitVec.ofNat 64 (siteAt j).offset at eq
  rw [BitVec.zero_add, BitVec.zero_add] at eq
  rw [BitVec.add_assoc, eq]

structure Active (c : Call) (p : Mapping) (s t : Machine) (i : Fin 28) : Prop where
  stable : Stable p s t
  loaded : Loaded c p t
  pc : t.regs.get? .PC = some (sitePC c.base i)
  stack : t.regs.get? .x2 = some c.descriptor

theorem Active.ready {c : Call} {p : Mapping} {s t : Machine} {i : Fin 28}
    (b : Boundary c p s) (a : Active c p s t i) : FetchContext (p.view t) t c.base i :=
  b.ready a.stable a.loaded i a.pc

theorem Active.register {c : Call} {p : Mapping} {s t : Machine} {i j : Fin 28}
    (a : Active c p s t i) (reg : Register) (word : RegisterType reg)
    (allow : volatile reg = true) (notSp : .x2 ≠ reg) (next : sequential 0 i = sitePC 0 j) :
    Active c p s (advanceRegister c.base i t reg word) j := by
  refine ⟨advance_stable a.stable _ _ reg word allow, a.loaded.memory rfl, ?_, ?_⟩
  · exact (read_put _ _ _).trans (congrArg some (pc_next _ _ _ next))
  · rw [advanceRegister, read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ notSp,
      prepare_read (by decide)]
    exact a.stack

theorem Active.write {c : Call} {p : Mapping} {s t : Machine} {i j : Fin 28}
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

theorem Active.load {c : Call} {p : Mapping} {s t : Machine} {i j : Fin 28}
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

theorem advance_known (base : Address) (i : Fin 28) (s : Machine) (reg : Register)
    (v : RegisterType reg) (apart : reg ≠ .PC) :
    (advanceRegister base i s reg v).regs.get? reg = some v := by
  rw [advanceRegister, read_put_other _ _ _ _ apart]
  exact read_put _ _ _

theorem advance_other (base : Address) (i : Fin 28) (s : Machine) (reg other : Register)
    (v : RegisterType reg) (pc : other ≠ .PC) (next : other ≠ .nextPC) (changed : other ≠ reg) :
    (advanceRegister base i s reg v).regs.get? other = s.regs.get? other := by
  rw [advanceRegister, read_put_other _ _ _ _ pc, read_put_other _ _ _ _ changed]
  exact prepare_read next

theorem store_other (p : Mapping) (base : Address) (i : Fin 28) (s : Machine)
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
    (fun _ regs _ start => by
      have ready := stack_enter start (by rw [regs]; exact b.stackPtr)
      have address : c.stack + (-64#64) = c.descriptor := by
        change _ = c.stack - 64#64
        rw [BitVec.sub_eq_add_neg]
      rw [address] at ready
      exact ready)
  refine ⟨edge,
    ⟨advance_stable (Stable.refl p s) _ 0 .x2 _ rfl, loaded.memory rfl, ?_, ?_⟩⟩
  · exact (read_put _ _ _).trans (congrArg some (pc_next _ 0 1 rfl))
  · change (put (put (prepare c.base 0 s) .x2 c.descriptor) .PC (sequential c.base 0)).regs.get? .x2 = _
    rw [read_put_other _ _ _ _ (by decide)]
    exact read_put _ _ _


omit placement in
private theorem read_x12 (s : Machine) (word : Address) (known : s.regs.get? .x12 = some word) :
    (rX_bits (r 12)).run s = .ok word s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 word known]

private theorem move {p : LinuxMapping} {s : Machine} {base : Address} {i : Fin 28}
    (ready : FetchContext p s base i)
    (src dst : regidx) (target : Register) (word : Address) (cast : Address → RegisterType target)
    (inst : (siteAt i).scalar = .RTYPE (src, r 0, dst, .ADD))
    (read : (rX_bits src).run (prepare base i s) = .ok word (prepare base i s))
    (write : ∀ m, (wX_bits dst word).run m = .ok () (put m target (cast word)))
    (notNext : .nextPC ≠ target) :
    fetchedStep base i s (advanceRegister base i s target (cast word)) := by
  apply ready.write_register target _ notNext
  rw [inst]
  exact execute_add _ (r 0) src dst 0 word _ rfl read (by change (wX_bits dst (0#64 + word)).run _ = _; rw [BitVec.zero_add]; exact write _)

private theorem Active.copy {c : Call} {p : Mapping} {s t : Machine} {i j : Fin 28}
    (b : Boundary c p s) (a : Active c p s t i)
    (src dst : regidx) (target : Register) (word : Address) (cast : Address → RegisterType target)
    (inst : (siteAt i).scalar = .RTYPE (src, r 0, dst, .ADD))
    (read : ∀ m, m.regs = (prepare c.base i t).regs → (rX_bits src).run m = .ok word m)
    (write : ∀ m, (wX_bits dst word).run m = .ok () (put m target (cast word)))
    (notNext : .nextPC ≠ target) (notSp : .x2 ≠ target) (allow : volatile target = true)
    (next : sequential 0 i = sitePC 0 j) (silent : observed c.base i t = wrapperEvent c i) :
    let u := advanceRegister c.base i t target (cast word)
    ClosedStep c p i t u ∧ Active c p s u j := by
  refine ⟨b.closeRegister a.stable a.loaded i a.pc target _ silent ?_,
    a.register target _ allow notSp next⟩
  intro m regs _ ready
  have same : (prepare c.base i m).regs = (prepare c.base i t).regs := by
    unfold prepare Discv5.RISCV64.LinuxRAM.put
    change _ = _
    rw [regs]
  exact move ready src dst target word cast inst (read _ same) write notNext

structure SetupWords (c : Call) (p : Mapping) (s : Machine) : Prop where
  start : mappedBytes (p.view s) (c.slot 0) 8 = BitVec.ofNat 64 c.geometry.start
  count : mappedBytes (p.view s) (c.slot 1) 8 = Slot.countWord (slotTable c.geometry)
  stride : mappedBytes (p.view s) (c.slot 2) 8 = 184#64
  link : mappedBytes (p.view s) (c.slot 7) 8 = c.caller
  node : mappedBytes (p.view s) (c.slot 3) 8 = c.node
  output : mappedBytes (p.view s) (c.slot 4) 8 = c.output

private theorem saveLink {c : Call} {p : Mapping} {s : Machine}
    (b : Boundary c p s) (loaded : Loaded c p s) :
    ∃ t, Prefix c p [0,1] s t ∧ Active c p s t 2 ∧
      t.regs.get? .x10 = some c.node ∧ t.regs.get? .x11 = some c.input ∧
      t.regs.get? .x12 = some c.output ∧
      mappedBytes (p.view t) (c.slot 7) 8 = c.caller ∧ Outside p s t [c.frame, c.out] := by
  let a := advanceRegister c.base 0 s .x2 c.descriptor
  obtain ⟨first, aActive⟩ := initial b loaded
  have link := (advance_other c.base 0 s .x2 .x1 c.descriptor (by decide) (by decide) (by decide)).trans b.returnPtr
  let d := storeAdvanced p c.base 1 a (c.slot 7) c.caller
  have stackA : a.regs.get? .x2 = some c.descriptor := aActive.stack
  obtain ⟨save, dActive, frame⟩ := Active.write (t := a) (i := 1) (j := 2) b aActive
    7 (r 1) 56 c.caller rfl
    (fun m regs => read_x1 m _ (by rw [regs, prepare_read (by decide)]; exact link)) rfl
    (by simp only [observed, wrapperEvent, show (1 : Fin 28).val = 1 from rfl, stackA, Option.map_some]) rfl
  have initialArg (reg : Register) (pc : reg ≠ .PC) (next : reg ≠ .nextPC) (sp : reg ≠ .x2) :
      d.regs.get? reg = s.regs.get? reg :=
    (store_other p c.base 1 a (c.slot 7) c.caller reg pc next).trans
      (advance_other c.base 0 s .x2 reg c.descriptor pc next sp)
  exact ⟨d, .cons first (.cons save (.nil _)), dActive,
    (initialArg .x10 (by decide) (by decide) (by decide)).trans b.statePtr,
    (initialArg .x11 (by decide) (by decide) (by decide)).trans b.inputPtr,
    (initialArg .x12 (by decide) (by decide) (by decide)).trans b.outputPtr,
    b.storedSlot 7 1 c.caller, (Outside.same rfl).trans frame⟩

private theorem prefixArguments {c : Call} {p : Mapping} {s : Machine}
    (b : Boundary c p s) (loaded : Loaded c p s) :
    ∃ t, Prefix c p [0,1,2,3,4] s t ∧ Active c p s t 5 ∧
      t.regs.get? .x10 = some c.node ∧ t.regs.get? .x12 = some c.input ∧
      mappedBytes (p.view t) (c.slot 7) 8 = c.caller ∧
      mappedBytes (p.view t) (c.slot 3) 8 = c.node ∧
      mappedBytes (p.view t) (c.slot 4) 8 = c.output ∧
      Outside p s t [c.frame, c.out] := by
  obtain ⟨d, save, act, node, input, out, link, frame⟩ := saveLink b loaded
  let u := storeAdvanced p c.base 2 d (c.slot 3) c.node
  obtain ⟨saveNode, uAct, keepU⟩ := Active.write (t := d) (i := 2) (j := 3) b act
    3 (r 10) 24 c.node rfl
    (fun m regs => read_x10 m _ (by rw [regs, prepare_read (by decide)]; exact node))
    rfl (by have sp := act.stack; simp only [observed, wrapperEvent,
      show (2 : Fin 28).val = 2 from rfl, sp, Option.map_some]) rfl
  have outU := (store_other p c.base 2 d (c.slot 3) c.node .x12 (by decide) (by decide)).trans out
  let v := storeAdvanced p c.base 3 u (c.slot 4) c.output
  obtain ⟨saveOut, vAct, keepV⟩ := Active.write (t := u) (i := 3) (j := 4) b uAct
    4 (r 12) 32 c.output rfl
    (fun m regs => read_x12 m _ (by rw [regs, prepare_read (by decide)]; exact outU))
    rfl (by have sp : u.regs.get? .x2 = some c.descriptor := uAct.stack; simp only [observed, wrapperEvent,
      show (3 : Fin 28).val = 3 from rfl, sp, Option.map_some]) rfl
  have inputV := (store_other p c.base 3 u (c.slot 4) c.output .x11 (by decide) (by decide)).trans
    ((store_other p c.base 2 d (c.slot 3) c.node .x11 (by decide) (by decide)).trans input)
  let w := advanceRegister c.base 4 v .x12 c.input
  obtain ⟨moveIn, wAct⟩ := Active.copy (t := v) (i := 4) (j := 5) b vAct (r 11) (r 12)
    .x12 c.input id rfl
    (fun m regs => read_x11 m _ (by rw [regs, prepare_read (by decide)]; exact inputV))
    (fun _ => rfl) (by decide) (by decide) rfl rfl rfl
  refine ⟨w, save.append (.cons saveNode (.cons saveOut (.cons moveIn (.nil _)))), wAct, ?_,
    advance_known _ 4 v .x12 _ (by decide), ?_, ?_, ?_,
    frame.trans (keepU.trans (keepV.trans (Outside.same rfl)))⟩
  · exact (advance_other c.base 4 v .x12 .x10 c.input (by decide) (by decide) (by decide)).trans
      ((store_other p c.base 3 u (c.slot 4) c.output .x10 (by decide) (by decide)).trans
        ((store_other p c.base 2 d (c.slot 3) c.node .x10 (by decide) (by decide)).trans node))
  · exact (b.otherSlot (i := 7) (j := 4) (t := u) (by decide) 3 c.output).trans
      ((b.otherSlot (i := 7) (j := 3) (t := d) (by decide) 2 c.node).trans link)
  · exact (b.otherSlot (i := 3) (j := 4) (t := u) (by decide) 3 c.output).trans
      (b.storedSlot (t := d) 3 2 c.node)
  · exact b.storedSlot (t := u) 4 3 c.output

private theorem Active.loadStore {c : Call} {p : Mapping} {s t : Machine} {i j k : Fin 28}
    (b : Boundary c p s) (a : Active c p s t i) (node : t.regs.get? .x10 = some c.node)
    (field : Nat) (reads : c.readable (c.node + BitVec.ofNat 64 field))
    (aligned : field % 8 = 0) (span : Span c.state (c.node + BitVec.ofNat 64 field) 8)
    (value : Address) (word : mappedBytes (p.view t) (c.node + BitVec.ofNat 64 field) 8 = value)
    (loadImm storeImm : BitVec 12) (slot : Slot)
    (loadInst : (siteAt i).scalar = .LOAD (loadImm, r 10, r 5, false, 8))
    (storeInst : (siteAt j).scalar = .STORE (storeImm, r 5, r 2, 8))
    (loadAddress : c.node + loadImm.signExtend 64 = c.node + BitVec.ofNat 64 field)
    (storeAddress : c.descriptor + storeImm.signExtend 64 = c.slot slot)
    (next : sequential 0 i = sitePC 0 j) (after : sequential 0 j = sitePC 0 k)
    (loadObs : observed c.base i t = wrapperEvent c i)
    (storeObs : ∀ u, u.regs.get? .x2 = some c.descriptor →
      observed c.base j u = wrapperEvent c j) :
    let u := advanceRegister c.base i t .x5 value
    let v := storeAdvanced p c.base j u (c.slot slot) value
    Prefix c p [i,j] t v ∧ Active c p s v k ∧
      (∀ r, r ≠ .x5 → r ≠ .PC → r ≠ .nextPC → v.regs.get? r = t.regs.get? r) ∧
      mappedBytes (p.view v) (c.slot slot) 8 = value ∧
      (∀ q, q ≠ slot → mappedBytes (p.view v) (c.slot q) 8 = mappedBytes (p.view t) (c.slot q) 8) ∧
      Outside p t v [c.frame, c.out] := by
  let u := advanceRegister c.base i t .x5 value
  obtain ⟨fetch, uActive⟩ := a.load b (r 10) (r 5) .x5 id loadImm c.node
    (c.node + BitVec.ofNat 64 field) value loadInst
    (fun m regs => read_x10 m _ (by rw [regs, prepare_read (by decide)]; exact node))
    reads loadAddress (aligned_offset _ field b.stateAligned aligned) word
    ⟨c.state, by simp [Call.loans], span⟩ write_x5 (by decide) (by decide) rfl loadObs next
  have val := advance_known c.base i t .x5 value (by decide)
  obtain ⟨save, vActive, memory⟩ := Active.write (t := u) (i := j) (j := k) b uActive slot
    (r 5) storeImm value storeInst
    (fun m regs => read_x5 m _ (by rw [regs, prepare_read (by decide)]; exact val))
    storeAddress (storeObs u uActive.stack) after
  refine ⟨.cons fetch (.cons save (.nil _)), vActive, ?_, b.storedSlot slot j value,
    ?_, (Outside.same rfl).trans memory⟩
  · intro reg changed pc nextPC
    exact (store_other p c.base j u (c.slot slot) value reg pc nextPC).trans
      (advance_other c.base i t .x5 reg value pc nextPC changed)
  · intro q different
    exact b.otherSlot different j value

private theorem materialize {c : Call} {p : Mapping} {s t : Machine}
    (b : Boundary c p s) (active : Active c p s t 9) :
    let u := advanceRegister c.base 9 t .x5 184#64
    ClosedStep c p 9 t u ∧ Active c p s u 10 := by
  have edge := b.closeRegister active.stable active.loaded 9 active.pc .x5 184#64 rfl
    (fun m _ _ ready => ready.write_register .x5 _ (by decide)
      (execute_addi _ _ (r 0) (r 5) 184 0 rfl rfl))
  exact ⟨edge, active.register .x5 _ rfl (by decide) (j := 10) rfl⟩

private theorem saveStride {c : Call} {p : Mapping} {s t : Machine}
    (b : Boundary c p s) (active : Active c p s t 9) :
    ∃ u, Prefix c p [9,10] t u ∧ Active c p s u 11 ∧
      (∀ r, r ≠ .x5 → r ≠ .PC → r ≠ .nextPC → u.regs.get? r = t.regs.get? r) ∧
      mappedBytes (p.view u) (c.slot 2) 8 = 184#64 ∧
      (∀ q, q ≠ 2 → mappedBytes (p.view u) (c.slot q) 8 = mappedBytes (p.view t) (c.slot q) 8) ∧
      Outside p t u [c.frame, c.out] := by
  let d := advanceRegister c.base 9 t .x5 184#64
  obtain ⟨constant, dActive⟩ := materialize b active
  have stackD : d.regs.get? .x2 = some c.descriptor := dActive.stack
  let e := storeAdvanced p c.base 10 d (c.slot 2) 184#64
  obtain ⟨save, eActive, memory⟩ := Active.write (t := d) (i := 10) (j := 11) b dActive
    2 (r 5) 16 184#64 rfl
    (fun m regs => read_x5 m _ (by rw [regs, prepare_read (by decide)]; exact advance_known _ 9 t .x5 _ (by decide)))
    rfl (by simp only [observed, wrapperEvent, show (10 : Fin 28).val = 10 from rfl, stackD, Option.map_some]) rfl
  have same : Outside p t d [c.frame, c.out] := Outside.same rfl
  have got : mappedBytes (p.view e) (c.slot 2) 8 = 184#64 := b.storedSlot 2 10 184#64
  refine ⟨e, .cons constant (.cons save (.nil _)), eActive, ?_, got, ?_, same.trans memory⟩
  · intro reg unchanged pc next
    exact (store_other p c.base 10 d (c.slot 2) 184#64 reg pc next).trans
      (advance_other c.base 9 t .x5 reg 184#64 pc next unchanged)
  · intro q different
    exact b.otherSlot different 10 184#64

private theorem materializeAndSave {c : Call} {p : Mapping} {s t : Machine}
    (b : Boundary c p s) (active : Active c p s t 9) :
    ∃ u, Prefix c p [9,10,11] t u ∧ Active c p s u 12 ∧
      u.regs.get? .x11 = some c.descriptor ∧
      (∀ r, r ≠ .x5 → r ≠ .x11 → r ≠ .PC → r ≠ .nextPC → u.regs.get? r = t.regs.get? r) ∧
      mappedBytes (p.view u) (c.slot 2) 8 = 184#64 ∧
      (∀ q, q ≠ 2 → mappedBytes (p.view u) (c.slot q) 8 = mappedBytes (p.view t) (c.slot q) 8) ∧
      Outside p t u [c.frame, c.out] := by
  obtain ⟨e, stored, eActive, regs, got, slots, memory⟩ := saveStride b active
  let u := advanceRegister c.base 11 e .x11 c.descriptor
  have stackE : e.regs.get? .x2 = some c.descriptor := eActive.stack
  obtain ⟨desc, uActive⟩ := Active.copy (t := e) (i := 11) (j := 12) b eActive
    (r 2) (r 11) .x11 c.descriptor id rfl
    (fun m regs => read_x2 m _ (by rw [regs, prepare_read (by decide)]; exact stackE))
    (fun m => write_x11 m _) (by decide) (by decide) rfl rfl rfl
  have agree : Outside p e u [c.frame, c.out] := Outside.same rfl
  refine ⟨u, stored.append (.cons desc (.nil _)), uActive,
    advance_known _ 11 e .x11 _ (by decide), ?_, got, slots, memory.trans agree⟩
  intro reg a rest pc next
  exact (advance_other c.base 11 e .x11 reg c.descriptor pc next rest).trans (regs reg a pc next)

theorem make_descriptor {c : Call} {p : Mapping} {s : Machine}
    (b : Boundary c p s) (loaded : Loaded c p s) :
    ∃ t, Prefix c p [0,1,2,3,4,5,6,7,8,9,10,11] s t ∧ Active c p s t 12 ∧
      t.regs.get? .x10 = some c.node ∧ t.regs.get? .x11 = some c.descriptor ∧
      t.regs.get? .x12 = some c.input ∧
      SetupWords c p t ∧ Outside p s t [c.frame, c.out] := by
  obtain ⟨d, args, dActive, atNode, atInput, link, nodeSaved, outSaved, keepD⟩ := prefixArguments b loaded
  let start := BitVec.ofNat 64 c.geometry.start
  have startWord : mappedBytes (p.view d) (c.node + 1328#64) 8 = start :=
    (protectedWord b.tableSpan b.frameState b.outputState keepD).trans b.tableWord
  let e := storeAdvanced p c.base 5 (advanceRegister c.base 5 d .x5 start) (c.slot 0) start
  obtain ⟨startSteps, eActive, eRegs, gotStart, eSlots, keepE⟩ :=
    Active.loadStore (i := 5) (j := 6) (k := 7) b dActive atNode 1328
      (.inr (.inl rfl)) (by decide) b.tableSpan start startWord 1328 0 0 rfl rfl rfl
      rfl rfl rfl
      (by simp only [observed, wrapperEvent, show (5 : Fin 28).val = 5 from rfl, atNode, Option.map_some])
      (by intro u sp; simp only [observed, wrapperEvent, show (6 : Fin 28).val = 6 from rfl, sp, Option.map_some])
  have keepSE := keepD.trans keepE
  have nodeE := (eRegs .x10 (by decide) (by decide) (by decide)).trans atNode
  let count := Slot.countWord (slotTable c.geometry)
  have countWord : mappedBytes (p.view e) (c.node + 1336#64) 8 = count :=
    (protectedWord b.countSpan b.frameState b.outputState keepSE).trans b.countWord
  obtain ⟨countSteps, fActive, fRegs, gotCount, fSlots, keepF⟩ :=
    Active.loadStore (i := 7) (j := 8) (k := 9) b eActive nodeE 1336
      (.inr (.inr (.inl rfl))) (by decide) b.countSpan count countWord 1336 8 1 rfl rfl rfl
      rfl rfl rfl
      (by simp only [observed, wrapperEvent, show (7 : Fin 28).val = 7 from rfl, nodeE, Option.map_some])
      (by intro u sp; simp only [observed, wrapperEvent, show (8 : Fin 28).val = 8 from rfl, sp, Option.map_some])
  obtain ⟨u, strideSteps, uActive, desc, uRegs, gotStride, uSlots, keepU⟩ := materializeAndSave b fActive
  have keep (reg : Register) (a : reg ≠ .x5) (d : reg ≠ .x11) (pc : reg ≠ .PC) (next : reg ≠ .nextPC) :=
    (uRegs reg a d pc next).trans ((fRegs reg a pc next).trans (eRegs reg a pc next))
  refine ⟨u, args.append (startSteps.append (countSteps.append strideSteps)), uActive,
    (keep .x10 (by decide) (by decide) (by decide) (by decide)).trans atNode,
    desc, (keep .x12 (by decide) (by decide) (by decide) (by decide)).trans atInput,
    ⟨(uSlots 0 (by decide)).trans ((fSlots 0 (by decide)).trans gotStart),
      (uSlots 1 (by decide)).trans gotCount, gotStride,
      (uSlots 7 (by decide)).trans ((fSlots 7 (by decide)).trans ((eSlots 7 (by decide)).trans link)),
      (uSlots 3 (by decide)).trans ((fSlots 3 (by decide)).trans ((eSlots 3 (by decide)).trans nodeSaved)),
      (uSlots 4 (by decide)).trans ((fSlots 4 (by decide)).trans ((eSlots 4 (by decide)).trans outSaved))⟩,
    keepSE.trans (keepF.trans keepU)⟩

theorem set_temporary {c : Call} {p : Mapping} {s t : Machine}
    (b : Boundary c p s) (a : Active c p s t 12) :
    let u := advanceRegister c.base 12 t .x13 c.temporary
    ClosedStep c p 12 t u ∧ Active c p s u 13 ∧
      u.regs.get? .x13 = some c.temporary := by
  have edge := b.closeRegister a.stable a.loaded 12 a.pc .x13 c.temporary rfl
    (fun m regs _ ready => by
      apply ready.write_register .x13 c.temporary (by decide)
      have pointer := read_x2 (prepare c.base 12 m) c.descriptor (by
        rw [prepare_read (by decide), regs]
        exact a.stack)
      exact execute_addi _ _ (r 2) (r 13) 40 c.descriptor pointer rfl)
  exact ⟨edge, a.register .x13 _ rfl (by decide) (j := 13) rfl,
    advance_known _ 12 t .x13 _ (by decide)⟩

end Libp2p.Peer.RISCV64
