import Proofs.OnSentARM64ReturnSteps

namespace Libp2p.OnSent.ARM64

open Arm64
open MplexHeader (Span Disjoint subspan)
open MplexHeader.ARM64 (sp_alignment)
open MplexHeader.ARM64.Memory (Agree write64_canRead)
open VarintLength.ARM64 (compareFlags ambient)

set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

private theorem event_step {base : Word} {s t : State} (i : Fin 21)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = site base i.val) (access : List (Word × Nat × Bool))
    (seen : (observed s instructions[i.val]!).2 = access)
    (safe : ∀ a n w, (a,n,w) ∈ access →
      (if w then s.mem.canWrite a n else s.mem.canRead a n) = true)
    (align : match instructions[i.val]! with
      | .stp .W64 _ _ mode | .ldp .W64 _ _ _ mode
      | .str _ _ mode | .ldr _ _ _ _ mode => mode.baseReg = .sp → s.spAligned = true
      | _ => True)
    (effect : (program base).evalInst instructions[i.val]! s = t) :
    Step base s t (site base i.val, access) := by
  apply wrapper_step i loaded running pc ⟨fun a n w h => safe a n w (seen ▸ h), align⟩ effect
  exact Prod.ext pc seen

private theorem no_access {base : Word} {s t : State} (i : Fin 21)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = site base i.val)
    (seen : (observed s instructions[i.val]!).2 = [])
    (align : match instructions[i.val]! with
      | .stp .W64 _ _ mode | .ldp .W64 _ _ _ mode
      | .str _ _ mode | .ldr _ _ _ _ mode => mode.baseReg = .sp → s.spAligned = true
      | _ => True)
    (effect : (program base).evalInst instructions[i.val]! s = t) :
    Step base s t (site base i.val, []) :=
  event_step i loaded running pc [] seen (fun _ _ _ h => (List.not_mem_nil h).elim) align effect

private theorem read_one {m : Memory} {p : Word} (readable : m.canRead p 8 = true) :
    ∀ a n w, (a,n,w) ∈ [(p,8,false)] →
      (if w then m.canWrite a n else m.canRead a n) = true := by
  intro a n w member
  simp only [List.mem_singleton, Prod.mk.injEq] at member
  obtain ⟨rfl,rfl,rfl⟩ := member
  exact readable

private theorem read_pair {m : Memory} {p q : Word}
    (first : m.canRead p 8 = true) (second : m.canRead q 8 = true) :
    ∀ a n w, (a,n,w) ∈ [(p,8,false),(q,8,false)] →
      (if w then m.canWrite a n else m.canRead a n) = true := by
  intro a n w member
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
  rcases member with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact first
  · exact second

private theorem write_one {m : Memory} {p : Word} (writable : m.canWrite p 8 = true) :
    ∀ a n w, (a,n,w) ∈ [(p,8,true)] →
      (if w then m.canWrite a n else m.canRead a n) = true := by
  intro a n w member
  simp only [List.mem_singleton, Prod.mk.injEq] at member
  obtain ⟨rfl,rfl,rfl⟩ := member
  exact writable

private theorem ready_aligned (s t : State) (hs : t.sp = frame s)
    (low : 48 ≤ s.sp.toNat) (initial : s.sp.toNat % 16 = 0) : t.spAligned = true := by
  apply (sp_alignment t).mpr
  rw [hs, frame_nat s low]
  omega

private theorem stack_read {base : Word} {s : State} {extent : Nat} {g : Conn.Geometry}
    (e : Entry base s extent g) (i : Fin 5) : s.mem.canRead (stackWord s i.val) 8 = true := by
  rw [stackWord_address]
  exact e.stackRead ⟨6 + i.val, by have := i.isLt; omega⟩

theorem load_offset {base : Word} {s t : State} {extent : Nat} {g : Conn.Geometry}
    (e : Entry base s extent g) (pc : t.pc = site base 6) (sp : t.sp = frame s)
    (running : t.status = .Running) (mem : t.mem = lookupMemory base s g) :
    Step base t ((t.writeReg64 .x8 (BitVec.ofNat 64 (resolved s g))).setPC (site base 7))
      (site base 6, [(stackWord s 4, 8, false)]) := by
  have aligned := ready_aligned s t sp (by have := e.frameExtent; omega) e.alignedStack
  have loaded : HasImage base t.mem := mem ▸ lookup_image e
  have rd : t.mem.canRead (stackWord s 4) 8 = true := mem ▸ lookup_read (stack_read e 4)
  have eq : t.sp + 32#64 = stackWord s 4 := by rw [sp]; rfl
  have result : t.mem.read64 (stackWord s 4) = BitVec.ofNat 64 (resolved s g) :=
    mem ▸ resolved_word e
  refine event_step 6 loaded running pc _ ?_ (read_one rd) (fun _ => aligned) ?_
  · change [(t.sp + 32#64, 8, false)] = _
    rw [eq]
  · change (program base).evalInst instructions[6]! t = _
    rw [load_result base t aligned (eq.symm ▸ rd)]
    change (t.writeReg64 .x8 (t.mem.read64 (t.sp + 32#64))).setPC (t.pc + 4#64) = _
    rw [eq, result, pc, site_next]

theorem test_offset {base : Word} {t : State}
    (image : HasImage base t.mem) (pc : t.pc = site base 7) (running : t.status = .Running) :
    Step base t (t.setPC (if t.readReg64 .x8 = 0 then site base 18 else site base 8))
      (site base 7, []) := by
  refine no_access 7 image running pc rfl trivial ?_
  change (program base).evalInst instructions[7]! t = _
  rw [branch_result]
  split <;> rename_i taken
  · change t.setPC (t.pc + 44#64) = _
    rw [pc, branch_miss]
  · simp only [if_neg taken, State.advancePC, pc, site_next]
    rfl

def returned (s t : State) : State :=
  let recovered := (t.writeReg64 .sp s.sp).writeReg64 .x29 (s.readReg64 .x29)
  (recovered.writeReg64 .lr (s.readReg64 .lr)).setPC (s.readReg64 .lr)

theorem finish {base : Word} {s t : State}
    (loaded : HasImage base t.mem) (pc : t.pc = site base 19)
    (sp : t.sp = frame s) (running : t.status = .Running)
    (aligned : t.spAligned = true)
    (read0 : t.mem.canRead (stackWord s 0) 8 = true)
    (read1 : t.mem.canRead (stackWord s 1) 8 = true)
    (value0 : t.mem.read64 (stackWord s 0) = s.readReg64 .x29)
    (value1 : t.mem.read64 (stackWord s 1) = s.readReg64 .lr) :
    Retires base [(site base 19, [(stackWord s 0, 8, false), (stackWord s 1, 8, false)]),
                   (site base 20, [])] t (returned s t) := by
  let restored := (t.writeReg64 .sp s.sp).writeReg64 .x29 (s.readReg64 .x29)
  let mid := (restored.writeReg64 .lr (s.readReg64 .lr)).setPC (site base 20)
  have eq0 : t.sp = stackWord s 0 := by
    rw [sp]
    show frame s = frame s + 0#64
    exact (BitVec.add_zero _).symm
  have eq1 : t.sp + 8#64 = stackWord s 1 := by rw [sp]; rfl
  have first : Step base t mid (site base 19,
      [(stackWord s 0, 8, false),(stackWord s 1, 8, false)]) := by
    refine event_step 19 loaded running pc _ ?_ (read_pair read0 read1) (fun _ => aligned) ?_
    · change [(t.sp, 8, false),(t.sp + 8#64, 8, false)] = _
      rw [eq1, eq0]
    · change (program base).evalInst instructions[19]! t = _
      rw [restore_pair base t aligned (eq0.symm ▸ read0) (eq1.symm ▸ read1)]
      let interim := (t.writeReg64 .sp (t.sp + 48#64)).writeReg64 .x29 (t.mem.read64 t.sp)
      change (interim.writeReg64 .lr (t.mem.read64 (t.sp + 8#64))).setPC (t.pc + 4#64) = _
      dsimp only [interim]
      rw [eq1, eq0, value0, value1, ← eq0, sp, restore_sp, pc, site_next]
  have last : Step base mid (returned s t) (site base 20, []) :=
    no_access (s := mid) 20 loaded running rfl rfl trivial (by
      change (program base).evalInst instructions[20]! mid = _
      rw [return_instruction]
      rfl)
  exact .next first (.next last (.done _))


private theorem next_effect (t : State) (base : Word) (i : Nat) (pc : t.pc = site base i) :
    t.advancePC = t.setPC (site base (i + 1)) := by
  change t.setPC (t.pc + 4#64) = _
  rw [pc, site_next]

private theorem write_permission_after_lookup {base : Word} {s : State} {g : Conn.Geometry}
    (a : Word) (n : Nat) :
    (lookupMemory base s g).canWrite a n = s.mem.canWrite a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [Memory.canWrite, Memory.allPerm, lookup_perm] at ih ⊢
                 rw [ih]

private theorem saved_after_update {base : Word} {s : State} {extent : Nat} {g : Conn.Geometry}
    (e : Entry base s extent g) {c : Change} (changeAt : reference (request s g) (wordsAt s) = some c)
    {p : Word} {n : Nat} (subframe : ∀ a, Span p n a → Span (s.sp - 96) 96 a) :
    Agree (finalMemory base s g) (lookupMemory base s g) p n := by
  obtain ⟨_, _, _, _, bound⟩ := update_slot changeAt e.valid
  unfold finalMemory
  rw [changeAt]
  apply Agree.write64 (fun _ _ => rfl)
  intro a inFrame changed
  exact e.stateFrame a (subspan bound changed) (subframe a inFrame)

private theorem loaded_after_update {base : Word} {s : State} {extent : Nat} {g : Conn.Geometry}
    (e : Entry base s extent g) {c : Change} (changeAt : reference (request s g) (wordsAt s) = some c) :
    HasImage base (finalMemory base s g) := by
  obtain ⟨_, _, _, _, bound⟩ := update_slot changeAt e.valid
  intro i
  obtain ⟨align, exec, word⟩ := lookup_image e i
  have keep : Agree (finalMemory base s g) (lookupMemory base s g) (site base i) 4 := by
    unfold finalMemory
    rw [changeAt]
    apply Agree.write64 (fun _ _ => rfl)
    intro a code state
    exact e.stateWrapper a (subspan bound state)
      (subspan (offset := 4 * i.val) (by have := i.isLt; omega) code)
  exact ⟨align, keep.canExec.trans exec, keep.read32.trans word⟩

def atFinish (base : Word) (s t : State) (g : Conn.Geometry) : State :=
  (t.writeReg64 .x0 (OnSent.status (reference (request s g) (wordsAt s)))).setMem
    (finalMemory base s g) |>.setPC (site base 19)

def tailPath (base : Word) (s : State) (g : Conn.Geometry) : List Access :=
  (match reference (request s g) (wordsAt s) with
    | none => [(site base 18, [])]
    | some update =>
      [(site base 8, [(stackWord s 2, 8, false), (stackWord s 3, 8, false)]),
       (site base 9, []), (site base 10, [(stateWord s update.address, 8, false)]),
       (site base 11, [(input s + 24, 8, false)]),
       (site base 12, []), (site base 13, []), (site base 14, []),
       (site base 15, [(stateWord s update.address, 8, true)]),
       (site base 16, []), (site base 17, [])])

theorem lookup_miss {base : Word} {s t : State} {g : Conn.Geometry}
    (miss : reference (request s g) (wordsAt s) = none) (pc : t.pc = site base 18)
    (memory : t.mem = lookupMemory base s g) (loaded : HasImage base t.mem)
    (running : t.status = .Running) :
    Retires base (tailPath base s g) t (atFinish base s t g) := by
  unfold tailPath
  rw [miss]
  refine .next (no_access 18 loaded running pc rfl trivial ?_) (.done _)
  change (program base).evalInst instructions[18]! t = _
  rw [set_miss]
  change (t.writeReg64 .x0 2).setPC (t.pc + 4#64) = _
  rw [pc, site_next]
  cases t
  simp [atFinish, finalMemory, miss, OnSent.status, State.setPC, State.setMem, State.writeReg64, ← memory]

/-- The write path updates the reference-selected record and nothing else. -/
theorem lookup_hit {base : Word} {s t : State} {extent : Nat} {g : Conn.Geometry} {c : Change}
    (e : Entry base s extent g) (hit : reference (request s g) (wordsAt s) = some c)
    (pc : t.pc = site base 8) (sp : t.sp = frame s)
    (memory : t.mem = lookupMemory base s g) (running : t.status = .Running)
    (offset : t.readReg64 .x8 = BitVec.ofNat 64 (resolved s g)) :
    ∃ final, Retires base (tailPath base s g) t final ∧ final.pc = site base 19 ∧
      final.sp = frame s ∧ final.status = .Running ∧ final.readReg64 .x0 = 0 ∧
      final.mem = finalMemory base s g ∧ ambient final = ambient t ∧
      (∀ i : BitVec 5, 19 ≤ i.toNat → final.readReg64 (.gpr i) = t.readReg64 (.gpr i)) := by
  have nonzero : resolved s g ≠ 0 := by
    intro h
    rw [(reference_miss h).1] at hit
    contradiction
  have h := reference_hit (rfl : Conn.lookup g (wordsAt s) (request s g).event.connection =
    resolved s g) nonzero
  have value := congrArg Change.value (Option.some.inj (hit.symm.trans h))
  have addr := congrArg Change.address (Option.some.inj (hit.symm.trans h))
  change c.address = resolved s g + inflightField at addr
  change c.value = subtract (wordsAt s (resolved s g + inflightField)) (request s g).event.count at value
  have value : c.value = subtract (wordsAt s c.address) (request s g).event.count := by
    rw [addr]
    exact value
  obtain ⟨_, _, _, _, bound⟩ := update_slot hit e.valid
  let dest := stateWord s c.address
  let old := wordsAt s c.address
  let count := (request s g).event.count
  let pos := node s + BitVec.ofNat 64 (resolved s g)
  have target : pos + 144#64 = dest := by
    dsimp [pos, dest, stateWord]
    rw [addr, BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  have active : HasImage base t.mem := memory ▸ lookup_image e
  have align := ready_aligned s t sp (by have := e.frameExtent; omega) e.alignedStack
  have keep2 : t.mem.read64 (stackWord s 2) = node s := memory ▸ saved_read base s g 2
  have keep3 : t.mem.read64 (stackWord s 3) = input s := memory ▸ saved_read base s g 3
  have read2 : t.mem.canRead (stackWord s 2) 8 = true := memory ▸ lookup_read (stack_read e 2)
  have read3 : t.mem.canRead (stackWord s 3) 8 = true := memory ▸ lookup_read (stack_read e 3)
  have canReadOld : t.mem.canRead dest 8 = true := memory ▸ lookup_read (e.stateRead c.address bound)
  have canReadCount : t.mem.canRead (input s + 24#64) 8 = true := memory ▸ lookup_read e.inputRead.2
  have canWriteOld : t.mem.canWrite dest 8 = true := by
    rw [memory, write_permission_after_lookup]
    exact e.updateWrite c hit
  have oldEq : t.mem.read64 dest = old := by
    rw [memory]
    exact ((memory_agree (base := base) (g := g) e.stateFrame).subspan bound).read64
  have countEq : t.mem.read64 (input s + 24#64) = count := by
    rw [memory]
    exact ((memory_agree (base := base) (g := g) e.inputFrame).subspan
      (offset := 24) (size := 8) (by decide)).read64
  have word2 : t.sp + 16#64 = stackWord s 2 := by rw [sp]; rfl
  have word3 : t.sp + 16#64 + 8#64 = stackWord s 3 := by rw [sp, BitVec.add_assoc]; rfl
  let u9 := ((t.writeReg64 .x0 (node s)).writeReg64 .x1 (input s)).setPC (site base 9)
  let u10 := (u9.writeReg64 .x8 pos).setPC (site base 10)
  let u11 := (u10.writeReg64 .x9 old).setPC (site base 11)
  let u12 := (u11.writeReg64 .x10 count).setPC (site base 12)
  let u13 := (u12.setPState (compareFlags count old)).setPC (site base 13)
  let u14 := (u13.writeReg64 .x10 (if (compareFlags count old).c then old else count)).setPC (site base 14)
  let u15 := (u14.writeReg64 .x9 c.value).setPC (site base 15)
  let u16 := (u15.setMem (finalMemory base s g)).setPC (site base 16)
  let u17 := (u16.writeReg64 .x0 0).setPC (site base 17)
  let u19 := u17.setPC (site base 19)
  have linkedFinal := loaded_after_update e hit
  have p8 : Step base t u9 (site base 8, [(stackWord s 2, 8, false), (stackWord s 3, 8, false)]) := by
    refine event_step 8 active running pc _ ?_ (read_pair read2 read3) (fun _ => align) ?_
    · change [(t.sp + 16#64, 8, false), (t.sp + 16#64 + 8#64, 8, false)] = _
      rw [word3, word2]
    · change (program base).evalInst instructions[8]! t = _
      rw [load_buffers base t align (word2.symm ▸ read2) (word3.symm ▸ read3)]
      change (((t.writeReg64 .x0 (t.mem.read64 (t.sp + 16#64))).writeReg64 .x1
        (t.mem.read64 (t.sp + 16#64 + 8#64)))).setPC (t.pc + 4#64) = _
      rw [word3, word2, keep2, keep3, pc, site_next]
  have p9 : Step base u9 u10 (site base 9, []) := by
    refine no_access 9 active running rfl rfl trivial ?_
    change (program base).evalInst instructions[9]! u9 = _
    rw [eval_address]
    have got : u9.readReg64 .x8 = BitVec.ofNat 64 (resolved s g) := offset
    have root : u9.readReg64 .x0 = node s := rfl
    rw [got, root]
    change (u9.writeReg64 .x8 pos).setPC (site base 9 + 4#64) = _
    rw [site_next]
  have p10 : Step base u10 u11 (site base 10, [(dest, 8, false)]) := by
    refine event_step (s := u10) 10 active running rfl _ ?_ (read_one canReadOld) (by intro wrong; cases wrong) ?_
    · change [(pos + 144#64, 8, false)] = _
      rw [target]
    · change (program base).evalInst instructions[10]! u10 = _
      have read : u10.mem.canRead (u10.readReg64 .x8 + 144#64) 8 = true := by
        change t.mem.canRead (pos + 144#64) 8 = true
        rw [target]
        exact canReadOld
      rw [load_inflight base u10 read]
      change (u10.writeReg64 .x9 (t.mem.read64 (pos + 144#64))).setPC (site base 10 + 4#64) = _
      rw [target, oldEq, site_next]
  have p11 : Step base u11 u12 (site base 11, [(input s + 24, 8, false)]) := by
    refine event_step (s := u11) 11 active running rfl _ rfl (read_one canReadCount)
      (by intro wrong; cases wrong) ?_
    change (program base).evalInst instructions[11]! u11 = _
    rw [load_count base u11 canReadCount]
    change (u11.writeReg64 .x10 (t.mem.read64 (input s + 24#64))).setPC (site base 11 + 4#64) = _
    rw [countEq, site_next]
  have p12 : Step base u12 u13 (site base 12, []) := by
    refine no_access 12 active running rfl rfl trivial ?_
    change (program base).evalInst instructions[12]! u12 = _
    rw [eval_compare]
    change (u12.setPState (compareFlags count old)).setPC (site base 12 + 4#64) = _
    rw [site_next]
  have p13 : Step base u13 u14 (site base 13, []) := by
    refine no_access 13 active running rfl rfl trivial ?_
    change (program base).evalInst instructions[13]! u13 = _
    rw [eval_select]
    change (u13.writeReg64 .x10 (if (compareFlags count old).c then old else count)).setPC (site base 13 + 4#64) = u14
    rw [site_next]
  have p14 : Step base u14 u15 (site base 14, []) := by
    refine no_access 14 active running rfl rfl trivial ?_
    change (program base).evalInst instructions[14]! u14 = _
    rw [eval_subtract]
    change (u14.writeReg64 .x9 (old - (if (compareFlags count old).c then old else count))).setPC (site base 14 + 4#64) = u15
    rw [clamp_select, ← value, site_next]
  have p15 : Step base u15 u16 (site base 15, [(dest, 8, true)]) := by
    refine event_step (s := u15) 15 active running rfl _ ?_ (write_one canWriteOld)
      (by intro wrong; cases wrong) ?_
    · change [(pos + 144#64, 8, true)] = _
      rw [target]
    · change (program base).evalInst instructions[15]! u15 = _
      have write : u15.mem.canWrite (u15.readReg64 .x8 + 144#64) 8 = true := by
        change t.mem.canWrite (pos + 144#64) 8 = true
        rw [target]
        exact canWriteOld
      rw [store_inflight base u15 write]
      change (u15.setMem (t.mem.write64 (pos + 144#64) c.value)).setPC (site base 15 + 4#64) = _
      rw [target, memory, site_next]
      simp [u16, finalMemory, hit, dest]
  have p16 : Step base u16 u17 (site base 16, []) := by
    refine no_access 16 linkedFinal running rfl rfl trivial ?_
    change (program base).evalInst instructions[16]! u16 = _
    rw [set_success]
    change (u16.writeReg64 .x0 0).setPC (site base 16 + 4#64) = _
    rw [site_next]
  have p17 : Step base u17 u19 (site base 17, []) := by
    refine no_access 17 linkedFinal running rfl rfl trivial ?_
    change (program base).evalInst instructions[17]! u17 = _
    rw [jump_finish]
    change u17.setPC (site base 17 + 8#64) = _
    rw [branch_finish]
  have abi : ∀ i : BitVec 5, 19 ≤ i.toNat → u19.readReg64 (.gpr i) = t.readReg64 (.gpr i) := by
    intro i bound
    have a : i ≠ 0#5 := by intro eq; rw [eq] at bound; contradiction
    have b : i ≠ 1#5 := by intro eq; rw [eq] at bound; contradiction
    have c : i ≠ 8#5 := by intro eq; rw [eq] at bound; contradiction
    have d : i ≠ 9#5 := by intro eq; rw [eq] at bound; contradiction
    have f : i ≠ 10#5 := by intro eq; rw [eq] at bound; contradiction
    simp [u19, u17, u16, u15, u14, u13, u12, u11, u10, u9, State.setPC, State.setMem,
      State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, a, b, c, d, f]
  refine ⟨u19, ?_, rfl, sp, running, rfl, rfl, rfl, abi⟩
  unfold tailPath
  rw [hit]
  exact .next p8 (.next p9 (.next p10 (.next p11 (.next p12 (.next p13
    (.next p14 (.next p15 (.next p16 (.next p17 (.done _))))))))))


theorem Retires.append {base : Word} {s t u : State} {first last : List Access}
    (front : Retires base first s t) (back : Retires base last t u) :
    Retires base (first ++ last) s u := by
  induction front with
  | done => exact back
  | next step _ ih => exact .next step (ih back)

private theorem callee_abi (base : Word) (s : State) (i : BitVec 5)
    (kept : 19 ≤ i.toNat) (notFrame : i ≠ 29#5) (notLink : i ≠ 30#5) :
    (calleeEntryState base s).readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
  have a : i ≠ 1#5 := by intro eq; rw [eq] at kept; contradiction
  have b : i ≠ 2#5 := by intro eq; rw [eq] at kept; contradiction
  simp [calleeEntryState, Slot.ARM64.x2, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
    a, b, notFrame, notLink]

theorem serial {base : Word} {s : State} {extent : Nat} {g : Conn.Geometry}
    (e : Entry base s extent g) :
    ∃ final, Retires base (fullTrace base s g) s final ∧
      final.readReg64 .x0 = OnSent.status (reference (request s g) (wordsAt s)) ∧
      final.mem = finalMemory base s g ∧ final.pc = s.readReg64 .lr ∧ final.sp = s.sp ∧
      ambient final = ambient s ∧
      ∀ i : BitVec 5, 19 ≤ i.toNat → final.readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
  obtain ⟨t, inner, pc, sp, memory, live, keptAmbient, keptRegs⟩ := invoke e
  let offset := BitVec.ofNat 64 (resolved s g)
  let u := (t.writeReg64 .x8 offset).setPC (site base 7)
  let v := u.setPC (if offset = 0 then site base 18 else site base 8)
  have getOff : u.readReg64 .x8 = offset := rfl
  have load : Step base t u (site base 6, [(stackWord s 4, 8, false)]) :=
    load_offset e pc sp live memory
  have test : Step base u v (site base 7, []) := by
    have loaded : HasImage base u.mem := memory ▸ lookup_image e
    simpa only [v, ← getOff] using test_offset loaded rfl live
  have statusMem : v.status = .Running ∧ v.mem = lookupMemory base s g := ⟨live, memory⟩
  have keepV (i : BitVec 5) (h : 19 ≤ i.toNat) : v.readReg64 (.gpr i) = t.readReg64 (.gpr i) := by
    have notOff : i ≠ 8#5 := by intro eq; rw [eq] at h; contradiction
    simp [v, u, State.readReg64, State.setPC, State.writeReg64, RegFile.read, RegFile.write, notOff]
  have resultTrace : ∃ w, Retires base (tailPath base s g) v w ∧ w.pc = site base 19 ∧
      w.sp = frame s ∧ w.status = .Running ∧
      w.readReg64 .x0 = OnSent.status (reference (request s g) (wordsAt s)) ∧
      w.mem = finalMemory base s g ∧ ambient w = ambient t ∧
      ∀ i : BitVec 5, 19 ≤ i.toNat → w.readReg64 (.gpr i) = t.readReg64 (.gpr i) := by
    cases found : reference (request s g) (wordsAt s) with
    | none =>
      have zero : resolved s g = 0 := by
        by_cases eq : resolved s g = 0
        · exact eq
        · rw [reference_hit (rfl : Conn.lookup g (wordsAt s) (request s g).event.connection =
            resolved s g) eq] at found
          contradiction
      have branch : v.pc = site base 18 := by
        change (if offset = 0 then site base 18 else site base 8) = _
        simp [offset, zero]
      have done := lookup_miss found branch statusMem.2 (statusMem.2 ▸ lookup_image e) statusMem.1
      refine ⟨atFinish base s v g, done, rfl, sp, live, ?_, rfl, rfl, ?_⟩
      · simp [atFinish, found, State.setMem, State.setPC, State.readReg64, State.writeReg64, RegFile.read,
          RegFile.write]
      · intro i h
        have notStatus : i ≠ 0#5 := by intro eq; rw [eq] at h; contradiction
        exact (show (atFinish base s v g).readReg64 (.gpr i) = v.readReg64 (.gpr i) from by
          simp [atFinish, State.readReg64, State.setPC, State.setMem, State.writeReg64, RegFile.read,
            RegFile.write, notStatus]).trans (keepV i h)
    | some change =>
      have ne : resolved s g ≠ 0 := by
        intro zero
        rw [(reference_miss zero).1] at found
        contradiction
      have hOff : offset ≠ 0 := by
        intro eq
        apply ne
        have h := congrArg BitVec.toNat eq
        simpa [offset, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (resolved_bound e.valid)] using h
      have branch : v.pc = site base 8 := by
        change (if offset = 0 then site base 18 else site base 8) = _
        simp only [if_neg hOff]
      obtain ⟨final, run, pc, sp, live, status, mem, ambientEq, regs⟩ :=
        lookup_hit e found branch sp statusMem.2 statusMem.1 getOff
      exact ⟨final, run, pc, sp, live, status, mem, ambientEq, fun i h => (regs i h).trans (keepV i h)⟩
  obtain ⟨w, run, atEnd, frameEq, liveW, result, memoryW, ambientW, regsW⟩ := resultTrace
  have agree (i : Fin 2) : Agree w.mem (lookupMemory base s g) (stackWord s i.val) 8 := by
    rw [memoryW]
    cases found : reference (request s g) (wordsAt s) with
    | none =>
      simp only [finalMemory, found]
      exact fun _ _ => rfl
    | some c =>
      apply saved_after_update e found
      rw [stackWord_address]
      exact fun _ inside => subspan (show 8*(6+i.val)+8 ≤ 96 by have := i.isLt; omega) inside
  have loaded : HasImage base w.mem := by
    rw [memoryW]
    cases found : reference (request s g) (wordsAt s) with
    | none => simpa only [finalMemory, found] using lookup_image e
    | some c => exact loaded_after_update e found
  have read0 : w.mem.canRead (stackWord s 0) 8 = true :=
    (agree 0).canRead.trans (lookup_read (stack_read e 0))
  have read1 : w.mem.canRead (stackWord s 1) 8 = true :=
    (agree 1).canRead.trans (lookup_read (stack_read e 1))
  have value0 : w.mem.read64 (stackWord s 0) = s.readReg64 .x29 :=
    (agree 0).read64.trans (saved_read base s g 0)
  have value1 : w.mem.read64 (stackWord s 1) = s.readReg64 .lr :=
    (agree 1).read64.trans (saved_read base s g 1)
  have align := ready_aligned s w frameEq (by have := e.frameExtent; omega) e.alignedStack
  have finishRun := finish loaded atEnd frameEq liveW align read0 read1 value0 value1
  have tail : Retires base (returnTrace base s g) t (returned s w) := by
    change Retires base (_ :: _ :: (tailPath base s g ++ _)) t (returned s w)
    exact .next load (.next test (run.append finishRun))
  have all := (prefix_run e).append (inner.append tail)
  refine ⟨returned s w, all, result, memoryW, rfl, rfl, ?_, ?_⟩
  · have wh : ambient (w.writeReg64 .sp s.sp) = (ambient w).writeReg64 .sp s.sp := rfl
    change ambient (w.writeReg64 .sp s.sp) = _
    rw [wh, ambientW, keptAmbient]
    rfl
  · intro i h
    by_cases frameReg : i = 29#5
    · subst i
      rfl
    by_cases linkReg : i = 30#5
    · subst i
      rfl
    have preserve : (returned s w).readReg64 (.gpr i) = w.readReg64 (.gpr i) := by
      simp [returned, State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write,
        frameReg, linkReg]
    exact preserve.trans ((regsW i h).trans ((keptRegs i h).trans (callee_abi base s i h frameReg linkReg)))

end Libp2p.OnSent.ARM64
