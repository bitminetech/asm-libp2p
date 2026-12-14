import Proofs.HashARM64Steps
import Proofs.VarintLengthARM64Concurrency

namespace Libp2p.Hash.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (ambient write64_outside)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

abbrev pcAt (base : Addr) (n : Nat) : Addr := atByte base (4 * n)

theorem observeAt {base : Addr} {initial s t : State} (site : Fin 16) (index : Nat)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = pcAt base site.val)
    (grant : accessGranted s instructions[site.val])
    (observed : observe s instructions[site.val] = eventAt base initial (site.val, index))
    (transition : effect site s = t) :
    ObservedStep (program base) s t (eventAt base initial (site.val, index)) := by
  rw [← transition, ← instruction_effect base site s grant, ← observed]
  apply ObservedStep.exec _ running _ (List.getElem_mem _) grant
  rw [pc]
  exact fetch_instruction loaded site

theorem Retires.trans {p : Program} {xs ys : List Access} {s t u : State}
    (a : Retires p xs s t) (b : Retires p ys t u) :
    Retires p (xs ++ ys) s u := by
  induction a with
  | done => exact b
  | next one _ ih => exact .next one (ih b)

structure Preserved (initial s : State) : Prop where
  lr : s.readReg64 .lr = initial.readReg64 .lr
  sp : s.sp = initial.sp
  ambient : ambient s = ambient initial
  output : s.readReg64 x2 = initial.readReg64 x2
  gpr : ∀ reg : BitVec 5, reg ∉ [0#5, 1#5, 3#5, 4#5, 5#5] →
    s.readReg64 (.gpr reg) = initial.readReg64 (.gpr reg)

structure LoopInv (base : Addr) (initial : State) (bytes : List UInt8) (i n : Nat)
    (s : State) : Prop where
  pc : s.pc = pcAt base 7
  mem : s.mem = initial.mem
  running : s.status = .Running
  kept : Preserved initial s
  remaining : s.readReg64 x1 = BitVec.ofNat 64 n
  cursor : s.readReg64 .x0 = atByte (initial.readReg64 .x0) i
  acc : s.readReg64 x3 = (bytes.take i).foldl mix offsetBasis
  multiplier : s.readReg64 x4 = prime
  count : i + n = bytes.length

private theorem nextPC {base cursor : Addr} (n : Nat)
    (pc : cursor = pcAt base n) : cursor + 4#64 = pcAt base (n + 1) := by
  rw [pc]
  simp [atByte, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]

private theorem init (base : Addr) (s : State) (bytes : List UInt8) (e : Entry base s bytes) :
    ∃ next, Retires (program base) (([0, 1, 2, 3, 4, 5, 6].map (·, 0)).map (eventAt base s)) s next ∧
      LoopInv base s bytes 0 bytes.length next := by
  let a := write s x1 (BitVec.ofNat 64 bytes.length)
  let b := write a x3 0x2325
  let c := write b x3 0x84222325
  let d := write c x3 0x9ce484222325
  let f := write d x3 offsetBasis
  let g := write f x4 0x1b3
  let next := write g x4 prime
  have pc0 : s.pc = pcAt base 0 := by simpa [atByte] using e.pc
  have pc1 : a.pc = pcAt base 1 := nextPC 0 pc0
  have pc2 : b.pc = pcAt base 2 := nextPC 1 pc1
  have pc3 : c.pc = pcAt base 3 := nextPC 2 pc2
  have pc4 : d.pc = pcAt base 4 := nextPC 3 pc3
  have pc5 : f.pc = pcAt base 5 := nextPC 4 pc4
  have pc6 : g.pc = pcAt base 6 := nextPC 5 pc5
  have pc7 : next.pc = pcAt base 7 := nextPC 6 pc6
  have step0 : effect 0 s = a := by simp only [effect, e.count]; rfl
  have o0 := observeAt 0 0 (initial := s) e.loaded e.running pc0
    (by change s.mem.canRead (s.readReg64 x1 + 0#64) 8 = true; simpa using e.countReadable)
    (by change (s.pc, some (false, s.readReg64 x1 + 0#64, 8)) = _;
        rw [pc0, BitVec.add_zero]; rfl) step0
  have o1 := observeAt 1 0 (initial := s) (s := a) e.loaded e.running pc1 trivial
    (by change (a.pc, none) = _; rw [pc1]; rfl) (show effect 1 a = b from rfl)
  have o2 := observeAt 2 0 (initial := s) (s := b) e.loaded e.running pc2 trivial
    (by change (b.pc, none) = _; rw [pc2]; rfl) (show effect 2 b = c from by
      simp [effect, b, c, write, State.advancePC, State.setPC, State.readReg64,
        State.writeReg64, RegFile.read, RegFile.write, offsetBasis, prime])
  have o3 := observeAt 3 0 (initial := s) (s := c) e.loaded e.running pc3 trivial
    (by change (c.pc, none) = _; rw [pc3]; rfl) (show effect 3 c = d from by
      simp [effect, c, d, write, State.advancePC, State.setPC, State.readReg64,
        State.writeReg64, RegFile.read, RegFile.write, offsetBasis, prime])
  have o4 := observeAt 4 0 (initial := s) (s := d) e.loaded e.running pc4 trivial
    (by change (d.pc, none) = _; rw [pc4]; rfl) (show effect 4 d = f from by
      simp [effect, d, f, write, State.advancePC, State.setPC, State.readReg64,
        State.writeReg64, RegFile.read, RegFile.write, offsetBasis, prime])
  have o5 := observeAt 5 0 (initial := s) (s := f) e.loaded e.running pc5 trivial
    (by change (f.pc, none) = _; rw [pc5]; rfl) (show effect 5 f = g from rfl)
  have o6 := observeAt 6 0 (initial := s) (s := g) e.loaded e.running pc6 trivial
    (by change (g.pc, none) = _; rw [pc6]; rfl) (show effect 6 g = next from by
      simp [effect, g, next, write, State.advancePC, State.setPC, State.readReg64,
        State.writeReg64, RegFile.read, RegFile.write, offsetBasis, prime])
  refine ⟨next, .next o0 (.next o1 (.next o2 (.next o3 (.next o4 (.next o5 (.next o6 (.done next))))))), ?_⟩
  refine ⟨pc7, rfl, e.running, ⟨rfl, rfl, rfl, rfl, ?_⟩, rfl, ?_, rfl, rfl, by simp⟩
  · intro i preserve
    have h1 : i ≠ 1#5 := fun h => preserve (by simp [h])
    have h3 : i ≠ 3#5 := fun h => preserve (by simp [h])
    have h4 : i ≠ 4#5 := fun h => preserve (by simp [h])
    simp [next, g, f, d, c, b, a, write, State.advancePC, State.setPC,
      State.readReg64, State.writeReg64, RegFile.read, RegFile.write, h1, h3, h4,
      Ne.symm h1, Ne.symm h3, Ne.symm h4]
  · change s.readReg64 .x0 = atByte (s.readReg64 .x0) 0
    simp [atByte]

private theorem image_transport {base : Addr} {m n : Memory} (image : HasImage base m)
    (equal : ∀ j : Fin (4 * words.length),
      n.cells (base + BitVec.ofNat 64 j.val) = m.cells (base + BitVec.ofNat 64 j.val)) :
    HasImage base n := by
  intro i
  obtain ⟨alignment, execute, bytes⟩ := image i
  have cell (j : Fin 4) :
      n.cells (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val) =
      m.cells (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val) := by
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using equal ⟨4 * i.val + j.val, by omega⟩
  have h0 := cell 0
  have h1 := cell 1
  have h2 := cell 2
  have h3 := cell 3
  change n.cells (_ + 0#64) = m.cells (_ + 0#64) at h0
  change n.cells (_ + 1#64) = m.cells (_ + 1#64) at h1
  change n.cells (_ + 2#64) = m.cells (_ + 2#64) at h2
  change n.cells (_ + 3#64) = m.cells (_ + 3#64) at h3
  simp only [BitVec.add_zero, BitVec.add_assoc] at h0 h1 h2 h3
  exact ⟨alignment,
    by simpa [Memory.canExec, Memory.allPerm, Memory.perm, Memory.rawPerm, BitVec.add_assoc, h0, h1, h2, h3] using execute,
    by simpa [Memory.read32, Memory.read8, BitVec.add_assoc, h0, h1, h2, h3] using bytes⟩


private theorem outputImage {base : Addr} {s : State} {input : List UInt8}
    (entry : Entry base s input) : HasImage base (referenceMemory s input) := by
  apply image_transport entry.loaded
  intro j
  apply write64_outside
  intro i eq
  exact entry.codeSeparate _ ⟨i, eq⟩ ⟨j, rfl⟩


structure Finished (initial final : State) (bytes : List UInt8) : Prop where
  mem : final.mem = referenceMemory initial bytes
  returned : final.pc = initial.readReg64 .lr
  status : final.readReg64 .x0 = 0
  running : final.status = .Running
  kept : Preserved initial final

private theorem finish (base : Addr) (initial s : State) (bytes : List UInt8) (i : Nat)
    (e : Entry base initial bytes) (inv : LoopInv base initial bytes i 0 s) :
    ∃ final, Retires (program base) ((loopSites i 0).map (eventAt base initial)) s final ∧
      Finished initial final bytes := by
  let a := s.setPC (pcAt base 13)
  let b := (a.setMem (referenceMemory initial bytes)).advancePC
  let c := write b .x0 0
  let final := c.setPC (initial.readReg64 .lr)
  have pc14 : b.pc = pcAt base 14 := nextPC 13 rfl
  have pc15 : c.pc = pcAt base 15 := nextPC 14 pc14
  have loaded : HasImage base s.mem := inv.mem.symm ▸ e.loaded
  have o7 := observeAt 7 i (initial := initial) loaded inv.running inv.pc trivial
    (by change (s.pc, none) = _; rw [inv.pc]; rfl)
    (show effect 7 s = a from by
      change branch s = a
      simp [branch, inv.remaining, a, inv.pc, atByte, BitVec.add_assoc])
  have acc : s.readReg64 x3 = digest bytes := by
    have all : i = bytes.length := by simpa using inv.count
    simpa [all, digest] using inv.acc
  have store : effect 13 a = b := by
    change (a.setMem (s.mem.write64 (s.readReg64 x2) (s.readReg64 x3))).advancePC = b
    rw [inv.mem, inv.kept.output, acc]
    rfl
  have o13 := observeAt 13 i (initial := initial) (s := a) loaded inv.running rfl
    (by change s.mem.canWrite (s.readReg64 x2 + 0#64) 8 = true
        simpa only [inv.mem, inv.kept.output, BitVec.add_zero] using e.writable)
    (by change (pcAt base 13, some (true, s.readReg64 x2 + 0#64, 8)) = _
        rw [inv.kept.output, BitVec.add_zero]; rfl) store
  have finalImage : HasImage base b.mem := outputImage e
  have o14 := observeAt 14 i (initial := initial) (s := b) finalImage inv.running pc14 trivial
    (by change (b.pc, none) = _; rw [pc14]; rfl) (show effect 14 b = c from rfl)
  have o15 := observeAt 15 i (initial := initial) (s := c) finalImage inv.running pc15 trivial
    (by change (c.pc, none) = _; rw [pc15]; rfl)
    (show effect 15 c = final from by change c.setPC (s.readReg64 .lr) = final; rw [inv.kept.lr])
  refine ⟨final, .next o7 (.next o13 (.next o14 (.next o15 (.done final)))),
    rfl, rfl, rfl, inv.running, inv.kept.lr, inv.kept.sp, ?_, inv.kept.output, ?_⟩
  · exact inv.kept.ambient
  · intro r h
    have h0 : r ≠ 0#5 := fun hr => h (by simp [hr])
    simpa [final, c, b, a, write, State.advancePC, State.setPC, State.setMem,
      State.readReg64, State.writeReg64, RegFile.read, RegFile.write, h0, Ne.symm h0]
      using inv.kept.gpr r h


private theorem advanceIndex (p : Addr) (i : Nat) :
    atByte p i + 1 = atByte p (i + 1) := by
  simp [atByte, BitVec.ofNat_add, BitVec.add_assoc]

private theorem readWriteSame (s : State) (r : BitVec 5) (v : Addr) (legal : r ≠ 31#5) :
    (write s (.gpr r) v).readReg64 (.gpr r) = v := by
  simp [write, State.advancePC, State.setPC, State.readReg64, State.writeReg64,
    RegFile.read, RegFile.write, legal]

private theorem readWriteOther (s : State) (r w : BitVec 5) (v : Addr) (separate : r ≠ w) :
    (write s (.gpr w) v).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  simp [write, State.advancePC, State.setPC, State.readReg64, State.writeReg64,
    RegFile.read, RegFile.write, separate, Ne.symm separate]
  by_cases h : r = 31#5 <;> by_cases k : w = 31#5 <;> simp [h, k, separate]

private theorem iteration (base : Addr) (initial s : State) (bytes : List UInt8) (i n : Nat)
    (e : Entry base initial bytes) (inv : LoopInv base initial bytes i (n + 1) s) :
    ∃ next, Retires (program base)
      (([7, 8, 9, 10, 11, 12].map (·, i)).map (eventAt base initial)) s next ∧
      LoopInv base initial bytes (i + 1) n next := by
  have count := inv.count
  have within : i < bytes.length := by omega
  let value := bytes[i]
  let a := s.advancePC
  let b := write (a.writeReg64 .x0 (atByte (initial.readReg64 .x0) (i + 1)))
    x5 (value.toBitVec.setWidth 64)
  let c := write b x3 (s.readReg64 x3 ^^^ value.toBitVec.setWidth 64)
  let d := write c x3 (mix (s.readReg64 x3) value)
  let f := write d x1 (BitVec.ofNat 64 n)
  let next := f.setPC (pcAt base 7)
  have pc8 : a.pc = pcAt base 8 := nextPC 7 inv.pc
  have pc9 : b.pc = pcAt base 9 := nextPC 8 pc8
  have pc10 : c.pc = pcAt base 10 := nextPC 9 pc9
  have pc11 : d.pc = pcAt base 11 := nextPC 10 pc10
  have pc12 : f.pc = pcAt base 12 := nextPC 11 pc11
  have loaded : HasImage base s.mem := inv.mem.symm ▸ e.loaded
  have countNat : (BitVec.ofNat 64 (n + 1)).toNat = n + 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    have := e.countFits
    have := inv.count
    omega
  have nonzero : BitVec.ofNat 64 (n + 1) ≠ 0 := by
    intro h
    rw [h] at countNat
    simp at countNat
  have known := e.data ⟨i, within⟩
  have readable : s.mem.canRead (s.readReg64 .x0) 1 = true := by
    rw [inv.mem, inv.cursor]
    exact known.1
  have byte : s.mem.read8 (s.readReg64 .x0) = value.toBitVec := by
    rw [inv.mem, inv.cursor]
    exact known.2
  have o7 := observeAt 7 i (initial := initial) (s := s) loaded inv.running inv.pc trivial
    (by change (s.pc, none) = _; rw [inv.pc]; rfl)
    (show effect 7 s = a from by
      as_aux_lemma =>
        change branch s = a
        rw [branch, inv.remaining]
        have flag : (BitVec.ofNat 64 (n + 1) == 0) = false := beq_eq_false_iff_ne.mpr nonzero
        simp only [flag, Bool.false_eq_true, if_false, a])
  have o8 := observeAt 8 i (initial := initial) (s := a) loaded inv.running pc8
    (by exact readable)
    (by change (a.pc, some (false, s.readReg64 .x0, 1)) = _
        rw [pc8, inv.cursor]; rfl)
    (show effect 8 a = b from by
      as_aux_lemma =>
        change write (a.writeReg64 .x0 (s.readReg64 .x0 + 1)) x5
          ((s.mem.read8 (s.readReg64 .x0)).setWidth 64) = b
        rw [byte, inv.cursor, advanceIndex])
  have o9 := observeAt 9 i (initial := initial) (s := b) loaded inv.running pc9 trivial
    (by change (b.pc, none) = _; rw [pc9]; rfl)
    (show effect 9 b = c from by
      as_aux_lemma =>
        change write b x3 (s.readReg64 x3 ^^^ (write _ x5 _).readReg64 x5) = c
        simp [write, c, State.advancePC, State.setPC, State.readReg64, State.writeReg64,
          RegFile.read, RegFile.write])
  have o10 := observeAt 10 i (initial := initial) (s := c) loaded inv.running pc10 trivial
    (by change (c.pc, none) = _; rw [pc10]; rfl)
    (show effect 10 c = d from by
      as_aux_lemma =>
        change write c x3 ((write _ x3 _).readReg64 x3 * s.readReg64 x4) = d
        rw [inv.multiplier]
        simp [mix, d, write, State.advancePC, State.setPC, State.readReg64,
          State.writeReg64, RegFile.read, RegFile.write])
  have o11 := observeAt 11 i (initial := initial) (s := d) loaded inv.running pc11 trivial
    (by change (d.pc, none) = _; rw [pc11]; rfl)
    (show effect 11 d = f from by
      as_aux_lemma =>
        change write d x1 (s.readReg64 x1 - 1) = f
        rw [inv.remaining, BitVec.ofNat_add]
        change write d x1 (BitVec.ofNat 64 n + 1#64 - 1#64) = f
        rw [BitVec.add_sub_cancel])
  have o12 := observeAt 12 i (initial := initial) (s := f) loaded inv.running pc12 trivial
    (by change (f.pc, none) = _; rw [pc12]; rfl)
    (show effect 12 f = next from by
      as_aux_lemma =>
        change f.setPC (f.pc - 20) = next
        simp only [pc12, next, atByte, BitVec.sub_eq_add_neg, BitVec.add_assoc]
        rfl)
  refine ⟨next, .next o7 (.next o8 (.next o9 (.next o10 (.next o11 (.next o12 (.done next)))))),
    rfl, inv.mem, inv.running, ⟨inv.kept.lr, inv.kept.sp, inv.kept.ambient, inv.kept.output, ?_⟩,
    ?_, ?_, ?_, inv.multiplier, by omega⟩
  · as_aux_lemma =>
      intro r preserve
      have h0 : r ≠ 0#5 := fun h => preserve (by simp [h])
      have h1 : r ≠ 1#5 := fun h => preserve (by simp [h])
      have h3 : r ≠ 3#5 := fun h => preserve (by simp [h])
      have h5 : r ≠ 5#5 := fun h => preserve (by simp [h])
      simpa [next, f, d, c, b, a, write, State.advancePC, State.setPC, State.readReg64,
        State.writeReg64, RegFile.read, RegFile.write, h0, h1, h3, h5,
        Ne.symm h0, Ne.symm h1, Ne.symm h3, Ne.symm h5] using inv.kept.gpr r preserve
  · as_aux_lemma =>
      simp [next, f, write, State.advancePC, State.setPC, State.readReg64,
        State.writeReg64, RegFile.read, RegFile.write]
  · change (write d x1 (BitVec.ofNat 64 n)).readReg64 (.gpr (0#5)) = _
    erw [readWriteOther _ 0 1 _ (by decide)]
    change (write c x3 (mix (s.readReg64 x3) value)).readReg64 (.gpr (0#5)) = _
    erw [readWriteOther _ 0 3 _ (by decide)]
    change (write b x3 (s.readReg64 x3 ^^^ value.toBitVec.setWidth 64)).readReg64 (.gpr (0#5)) = _
    erw [readWriteOther _ 0 3 _ (by decide)]
    change (write (a.writeReg64 .x0 _) x5 _).readReg64 (.gpr (0#5)) = _
    erw [readWriteOther _ 0 5 _ (by decide)]
    simp [State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  · rw [List.take_succ_eq_append_getElem within, List.foldl_append]
    change (write d x1 (BitVec.ofNat 64 n)).readReg64 x3 = _
    rw [readWriteOther _ 3 1 _ (by decide)]
    change (write c x3 (mix (s.readReg64 x3) value)).readReg64 x3 = _
    rw [readWriteSame _ 3 _ (by decide), inv.acc]
    rfl



private theorem loop (base : Addr) (initial : State) (bytes : List UInt8) (e : Entry base initial bytes)
    (n i : Nat) (s : State) (inv : LoopInv base initial bytes i n s) :
    ∃ final, Retires (program base) ((loopSites i n).map (eventAt base initial)) s final ∧
      Finished initial final bytes := by
  induction n generalizing i s with
  | zero => exact finish base initial s bytes i e inv
  | succ n ih =>
    obtain ⟨next, before, invariant⟩ := iteration base initial s bytes i n e inv
    obtain ⟨final, suffix, finished⟩ := ih (i + 1) next invariant
    exact ⟨final, by simpa only [loopSites, List.map_append] using before.trans suffix, finished⟩

theorem execute (base : Addr) (s : State) (bytes : List UInt8) (e : Entry base s bytes) :
    ∃ final, Retires (program base) (callTrace base s bytes) s final ∧ Finished s final bytes := by
  obtain ⟨afterSetup, before, inv⟩ := init base s bytes e
  obtain ⟨final, suffix, finished⟩ := loop base s bytes e bytes.length 0 afterSetup inv
  exact ⟨final, by simpa only [callTrace, List.map_append] using before.trans suffix, finished⟩

end Libp2p.Hash.ARM64
