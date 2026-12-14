import Proofs.FanoutClearTopicRISCV64Spill

noncomputable section
namespace Libp2p.FanoutClearTopic.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation)
open VarintLength.RISCV64 (patchWord region_contains_offset)
open ConnHandle.RISCV64 (read_x10 read_x11)

set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

theorem spilledWordOutside {c : Call} {p : Mapping} {s t : Machine} {save : Fin 5 → Address}
    {n : Nat} (e : Entry c p s) (stage : SpillStage c p s t save n)
    (b : Address) (separate : ∀ i < 8, ∀ x, c.frame.Contains x →
      p.physical (b + BitVec.ofNat 64 i) ≠ p.physical x) :
    mappedBytes (p.view t) b 8 = mappedBytes (p.view s) b 8 := by
  let apply (m : Machine) (j : Nat) :=
    if fit : j < 5 then patchWord m (p.physical (c.slot j)) (save ⟨j,fit⟩) else m
  have kept (m : Machine) (js : List Nat) :
      mappedBytes (p.view (js.foldl apply m)) b 8 = mappedBytes (p.view m) b 8 := by
    induction js generalizing m with
    | nil => rfl
    | cons j rest ih =>
      change mappedBytes (p.view (rest.foldl apply (apply m j))) _ _ = _
      rw [ih]
      unfold apply
      split
      · rename_i bound
        have writable : c.writable (c.slot j) := Or.inl ⟨⟨j,by omega⟩,rfl⟩
        have inside : Span c.frame (c.slot j) 8 := by
          intro k hk
          unfold Call.slot address
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          exact region_contains_offset _ e.frameValid _ (by change 8*j+k < 64; omega)
        exact e.unchanged (t := m) writable _ (fun i hi k hk => separate i hi _ (inside k hk))
      · rfl
  have before : mappedBytes (p.view t) b 8 =
      mappedBytes (p.view ((List.range n).foldl apply s)) b 8 := by
    apply MplexHeader.RISCV64.mapped_equal
    intro i hi
    change (t.mem[(p.physical (b + BitVec.ofNat 64 i)).toNat]?).getD 0 = _
    rw [stage.memory]
    rfl
  exact before.trans (kept s _)

theorem spilledQuery {c : Call} {p : Mapping} {s t : Machine} {save : Fin 5 → Address}
    {n : Nat} (e : Entry c p s) (stage : SpillStage c p s t save n)
    {o : Nat} (valid : o + 8 ≤ 16) :
    mappedBytes (p.view t) (address c.request.query o) 8 = c.request.read (address c.request.query o) := by
  refine (spilledWordOutside e stage _ ?_).trans (e.queryWord o valid)
  intro i hi w frame
  have input : c.arg.Contains (address c.request.query o + BitVec.ofNat 64 i) := by
    unfold address
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have argValid : c.arg.Valid := e.geometry.querySpan
    exact region_contains_offset c.arg argValid _ (by change o + i < 16; omega)
  exact (e.frameInput w frame _ input).symm

private theorem readyAddress (base : Address) (i j : Fin 39)
    (ok : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    sequential base i = sitePC base j := by
  rw [sequential, sitePC, sitePC, BitVec.add_assoc, ← BitVec.ofNat_add, ok]

theorem advancePc (base : Address) (i j : Fin 39) (s : Machine) (r : Register)
    (word : RegisterType r) (ok : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    (advanceRegister base i s r word).regs.get? .PC = some (sitePC base j) := by
  rw [← readyAddress base i j ok]
  exact read_put _ _ _

theorem advanceKnown (base : Address) (i : Fin 39) (s : Machine) (r : Register)
    (word : RegisterType r) (apart : r ≠ .PC) :
    (advanceRegister base i s r word).regs.get? r = some word := by
  unfold advanceRegister
  rw [read_put_other _ _ _ _ apart]
  exact read_put _ _ _

theorem mappedAdvance (p : Mapping) (base : Address) (i : Fin 39) (s : Machine)
    (r : Register) (word : RegisterType r) (a : Address) (n : Nat) :
    mappedBytes (p.view (advanceRegister base i s r word)) a n = mappedBytes (p.view s) a n := rfl

private theorem moveState {c : Call} {p : Mapping} {s t : Machine} (e : Entry c p s)
    (stage : SpillStage c p s t (n := 5) save) :
    let u := advanceRegister c.base 6 t .x9 c.request.state
    ClosedStep c p t u (wrapperEvent c 0 6) ∧ Stable p s u ∧ Loaded c p u ∧
      u.regs.get? .PC = some (sitePC c.base 7) := by
  have known : (prepare c.base 6 t).regs.get? .x10 = some c.request.state :=
    (prepareRead (by decide)).trans ((stage.unchanged _ (by decide) (by decide) (by decide)).trans e.stateArg)
  have effect : (QEvent.RISCV64.executeScalar (siteAt 6).scalar).run (prepare c.base 6 t) =
      .ok (.Retire_Success ()) (put (prepare c.base 6 t) .x9 c.request.state) := by
    let m := prepare c.base 6 t
    have writer : (wX_bits (.Regidx 9) (0#64 + c.request.state)).run m =
        .ok () (put m .x9 (0#64 + c.request.state)) := rfl
    have effect := ShellSize.RISCV64.execute_add m (.Regidx 0) (.Regidx 10) (.Regidx 9)
      0 c.request.state _ (by rfl) (read_x10 _ _ known) writer
    rw [BitVec.zero_add] at effect
    exact effect
  exact ⟨e.closedWriteRegister stage.stable stage.loaded 6 stage.pc .x9 _ (by decide) effect,
    advance_stable stage.stable _ 6 .x9 _ rfl, stage.loaded.memory rfl,
    advancePc _ 6 7 _ .x9 _ rfl⟩

private theorem readInput {c : Call} {p : Mapping} {s t : Machine}
    (e : Entry c p s) (stable : Stable p s t) (loaded : Loaded c p t) (i : Fin 39)
    (o : Nat) (fit : o + 8 ≤ 16) (dst : regidx) (reg : Register) (castWord : Address → RegisterType reg)
    (pc : t.regs.get? .PC = some (sitePC c.base i)) (input : t.regs.get? .x11 = some c.request.query)
    (known : mappedBytes (p.view t) (address c.request.query o) 8 = c.request.read (address c.request.query o))
    (instruction : (siteAt i).scalar = .LOAD (BitVec.ofNat 12 o, .Regidx 11, dst, false, 8))
    (extended : (BitVec.ofNat 12 o).signExtend 64 = BitVec.ofNat 64 o)
    (permitted : c.readable (address c.request.query o)) (multiple : o % 8 = 0)
    (writer : ∀ val, (wX_bits dst val).run (prepare c.base i t) = .ok () (put (prepare c.base i t) reg (castWord val)))
    (distinct : .nextPC ≠ reg) (writable : volatile reg = true) :
    let a := address c.request.query o
    let u := advanceRegister c.base i t reg (castWord (c.request.read a))
    ClosedStep c p t u (observed c.base (siteAt i) t) ∧ Stable p s u ∧ Loaded c p u := by
  have query : (prepare c.base i t).regs.get? .x11 = some c.request.query := (prepareRead (by decide)).trans input
  have eq : c.request.query + (BitVec.ofNat 12 o).signExtend 64 = address c.request.query o := by
    rw [extended]
    rfl
  have align : (address c.request.query o).toNat % 8 = 0 := by
    have noWrap := e.geometry.querySpan
    have aligned := e.geometry.queryAligned
    unfold address
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : o < 2^64),
      Nat.mod_eq_of_lt (by omega : c.request.query.toNat + o < 2^64)]
    omega
  have next := e.closedLoad stable loaded i pc (.Regidx 11) dst reg castWord (BitVec.ofNat 12 o) c.request.query
    (address c.request.query o) instruction (read_x11 _ _ query) permitted eq align writer distinct writable
  rw [known] at next
  exact next

structure ScanStart (c : Call) (p : Mapping) (s t : Machine) (save : Fin 5 → Address) where
  run : ClosedRun c p (([0,1,2,3,4,5,6,7,8,9,10] : List (Fin 39)).map (wrapperEvent c 0)) s t
  stable : Stable p s t
  loaded : Loaded c p t
  pc : t.regs.get? .PC = some (sitePC c.base 11)
  stack : t.regs.get? .x2 = some c.frameBase
  stateReg : t.regs.get? .x9 = some c.request.state
  topicReg : t.regs.get? .x20 = some (BitVec.ofNat 64 c.request.topic)
  addressReg : t.regs.get? .x18 = some (address c.request.state c.request.topicOffset)
  indexReg : t.regs.get? .x19 = some 0#64
  memory : t.mem = ((List.range 5).foldl (fun m j =>
    if fit : j < 5 then patchWord m (p.physical (c.slot j)) (save ⟨j,fit⟩) else m) s).mem

structure QueryReady (c : Call) (p : Mapping) (s t : Machine) (save : Fin 5 → Address) where
  run : ClosedRun c p (wrapperEvent c 0 0 :: spillTrace c 5 ++
    ([6,7,8] : List (Fin 39)).map (wrapperEvent c 0)) s t
  stable : Stable p s t
  loaded : Loaded c p t
  pc : t.regs.get? .PC = some (sitePC c.base 9)
  stack : t.regs.get? .x2 = some c.frameBase
  stateReg : t.regs.get? .x9 = some c.request.state
  topicReg : t.regs.get? .x20 = some (BitVec.ofNat 64 c.request.topic)
  offsetReg : t.regs.get? .x18 = some (BitVec.ofNat 64 c.request.topicOffset)
  memory : t.mem = ((List.range 5).foldl (fun m j =>
    if fit : j < 5 then patchWord m (p.physical (c.slot j)) (save ⟨j,fit⟩) else m) s).mem

theorem enterQuery {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s) (save : Saved c s) :
    ∃ f, QueryReady c p s f save.word := by
  obtain ⟨a, spills⟩ := spillPrefix e save 5 (by decide)
  let b := advanceRegister c.base 6 a .x9 c.request.state
  obtain ⟨step6, stable6, loaded6, pc6⟩ := moveState e spills
  have arg6 : b.regs.get? .x11 = some c.request.query :=
    (advanceRegOther _ _ _ _ _ (by decide) (by decide) (by decide)).trans
      ((spills.unchanged _ (by decide) (by decide) (by decide)).trans e.inputArg)
  have topic : mappedBytes (p.view b) (address c.request.query 0) 8 =
      c.request.read (address c.request.query 0) := spilledQuery e spills (by decide)
  let d := advanceRegister c.base 7 b .x20 (c.request.read (address c.request.query 0))
  have w20 (u : Address) : (wX_bits (.Regidx 20) u).run (prepare c.base 7 b) =
      .ok () (put (prepare c.base 7 b) .x20 u) := rfl
  obtain ⟨read7, stable7, loaded7⟩ :=
    readInput e stable6 loaded6 7 0 (by decide) (.Regidx 20) .x20 id pc6 arg6 topic rfl rfl
      (Or.inr (Or.inl (BitVec.add_zero _))) rfl w20 (by decide) rfl
  have obs7 : observed c.base (siteAt 7) b = wrapperEvent c 0 7 := by
    change (⟨_, _, (b.regs.get? .x11).map (fun a => (false, a + 0#64, 8))⟩ : Observation) = _
    rw [arg6, Option.map_some, BitVec.add_zero]
    rfl
  have step7 : ClosedStep c p b d (wrapperEvent c 0 7) := obs7 ▸ read7
  have arg7 : d.regs.get? .x11 = some c.request.query :=
    (advanceRegOther _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg6
  have offset : mappedBytes (p.view d) (address c.request.query 8) 8 =
      c.request.read (address c.request.query 8) := spilledQuery e spills (by decide)
  have pc7 : d.regs.get? .PC = some (sitePC c.base 8) := advancePc _ 7 8 _ .x20 _ rfl
  let f := advanceRegister c.base 8 d .x18 (c.request.read (address c.request.query 8))
  have w18 (u : Address) : (wX_bits (.Regidx 18) u).run (prepare c.base 8 d) =
      .ok () (put (prepare c.base 8 d) .x18 u) := rfl
  obtain ⟨read8, stable8, loaded8⟩ :=
    readInput e stable7 loaded7 8 8 (by decide) (.Regidx 18) .x18 id pc7 arg7 offset rfl rfl
      (Or.inr (Or.inr (Or.inl rfl))) rfl w18 (by decide) rfl
  have obs8 : observed c.base (siteAt 8) d = wrapperEvent c 0 8 := by
    change (⟨_, _, (d.regs.get? .x11).map (fun a => (false, a + 8#64, 8))⟩ : Observation) = _
    rw [arg7]
    rfl
  have step8 : ClosedStep c p d f (wrapperEvent c 0 8) := obs8 ▸ read8
  have pc8 : f.regs.get? .PC = some (sitePC c.base 9) := advancePc _ 8 9 _ .x18 _ rfl
  have node : f.regs.get? .x9 = some c.request.state := by
    rw [show f.regs.get? .x9 = d.regs.get? .x9 from advanceRegOther _ _ _ _ _ (by decide) (by decide) (by decide),
      show d.regs.get? .x9 = b.regs.get? .x9 from advanceRegOther _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact advanceKnown _ _ _ .x9 _ (by decide)
  have topicWord : f.regs.get? .x20 = some (BitVec.ofNat 64 c.request.topic) := by
    rw [show f.regs.get? .x20 = d.regs.get? .x20 from advanceRegOther _ _ _ _ _ (by decide) (by decide) (by decide)]
    have word : c.request.read (address c.request.query 0) = BitVec.ofNat 64 c.request.topic := by
      simp [address, Input.topic, BitVec.ofNat_toNat]
    exact (advanceKnown _ _ _ .x20 _ (by decide)).trans (congrArg some word)
  have offWord : c.request.read (address c.request.query 8) = BitVec.ofNat 64 c.request.topicOffset := by
    simp [Input.topicOffset, BitVec.ofNat_toNat]
  have trace : ClosedRun c p (wrapperEvent c 0 0 :: spillTrace c 5 ++
      ([6,7,8] : List (Fin 39)).map (wrapperEvent c 0)) s f :=
    spills.ran.append (.next step6 (.next step7 (.next step8 (.done _))))
  have stackB : b.regs.get? .x2 = some c.frameBase := by
    rw [advanceRegOther _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact spills.stack
  have stackD : d.regs.get? .x2 = some c.frameBase := by
    rw [advanceRegOther _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact stackB
  have stackF : f.regs.get? .x2 = some c.frameBase := by
    rw [advanceRegOther _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact stackD
  exact ⟨f, ⟨trace, stable8, loaded8, pc8, stackF, node, topicWord,
    (advanceKnown _ _ _ .x18 _ (by decide)).trans (congrArg some offWord), spills.memory⟩⟩

theorem enterScan {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s) (save : Saved c s) :
    ∃ t, ScanStart c p s t save.word := by
  obtain ⟨f, q⟩ := enterQuery e save
  have stable8 := q.stable
  have loaded8 := q.loaded
  have pc8 := q.pc
  have node := q.stateReg
  let g := advanceRegister c.base 9 f .x18 (address c.request.state c.request.topicOffset)
  have add : (QEvent.RISCV64.executeScalar (siteAt 9).scalar).run (prepare c.base 9 f) =
      .ok (.Retire_Success ()) (put (prepare c.base 9 f) .x18 (address c.request.state c.request.topicOffset)) := by
    let m := prepare c.base 9 f
    have off : m.regs.get? .x18 = some (BitVec.ofNat 64 c.request.topicOffset) :=
      (prepareRead (by decide)).trans q.offsetReg
    have state : m.regs.get? .x9 = some c.request.state := (prepareRead (by decide)).trans node
    have write : (wX_bits (.Regidx 18) ((BitVec.ofNat 64 c.request.topicOffset) + c.request.state)).run m =
        .ok () (put m .x18 ((BitVec.ofNat 64 c.request.topicOffset) + c.request.state)) := rfl
    have effect := ShellSize.RISCV64.execute_add m (.Regidx 18) (.Regidx 9) (.Regidx 18)
      (BitVec.ofNat 64 c.request.topicOffset) c.request.state _ (readX18 _ _ off) (readX9 _ _ state) write
    rw [BitVec.add_comm (BitVec.ofNat 64 c.request.topicOffset) c.request.state] at effect
    exact effect
  have step9 : ClosedStep c p f g (wrapperEvent c 0 9) :=
    e.closedWriteRegister stable8 loaded8 9 pc8 .x18 _ (by decide) add
  have stable9 : Stable p s g := advance_stable stable8 _ 9 .x18 _ rfl
  have loaded9 : Loaded c p g := loaded8.memory rfl
  have pc9 : g.regs.get? .PC = some (sitePC c.base 10) := advancePc _ 9 10 _ .x18 _ rfl
  let u := advanceRegister c.base 10 g .x19 0#64
  have zero : (QEvent.RISCV64.executeScalar (siteAt 10).scalar).run (prepare c.base 10 g) =
      .ok (.Retire_Success ()) (put (prepare c.base 10 g) .x19 0#64) := by
    exact ShellSize.RISCV64.execute_addi _ _ (.Regidx 0) (.Regidx 19) 0 0 rfl rfl
  have step10 : ClosedStep c p g u (wrapperEvent c 0 10) :=
    e.closedWriteRegister stable9 loaded9 10 pc9 .x19 0 (by decide) zero
  have trace : ClosedRun c p (([0,1,2,3,4,5,6,7,8,9,10] : List (Fin 39)).map (wrapperEvent c 0)) s u := by
    have run := q.run.append (.next step9 (.next step10 (.done _)))
    exact run
  refine ⟨u, ⟨trace, advance_stable stable9 _ 10 .x19 _ rfl, loaded9.memory rfl,
    advancePc _ 10 11 _ .x19 _ rfl, ?_, ?_, ?_, ?_, advanceKnown _ _ _ .x19 _ (by decide), q.memory⟩⟩
  · exact (advanceRegOther _ _ _ _ _ (by decide) (by decide) (by decide)).trans
      ((advanceRegOther _ _ _ _ _ (by decide) (by decide) (by decide)).trans q.stack)
  · exact (advanceRegOther _ _ _ _ _ (by decide) (by decide) (by decide)).trans
      ((advanceRegOther _ _ _ _ _ (by decide) (by decide) (by decide)).trans node)
  · exact (advanceRegOther _ _ _ _ _ (by decide) (by decide) (by decide)).trans
      ((advanceRegOther _ _ _ _ _ (by decide) (by decide) (by decide)).trans q.topicReg)
  · exact (advanceRegOther _ _ _ _ _ (by decide) (by decide) (by decide)).trans
      (advanceKnown _ _ _ .x18 _ (by decide))

end Libp2p.FanoutClearTopic.RISCV64
