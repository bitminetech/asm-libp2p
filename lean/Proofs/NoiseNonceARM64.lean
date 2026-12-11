import Models.NoiseNonceARM64
import Proofs.NoiseNonce
import Proofs.VarintLengthARM64Concurrency

namespace Libp2p.NoiseNonce.ARM64

open Arm64

theorem fetch_instruction {base : BitVec 64} {memory : Memory}
    (loaded : ImageLoaded base memory) (i : Fin 7) :
    (program base).fetchMem memory (base + offset i) = some instructions[i.val]! := by
  obtain ⟨aligned, executable, word⟩ := loaded i
  have decodes : decode words[i.val] = some instructions[i.val]! := by
    have atSite := congrArg (fun list : List (Option Instr) => list[i.val]?) image_decode
    dsimp only at atSite
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
      List.getElem?_eq_getElem (show i.val < instructions.length from i.isLt)] at atSite
    simpa [getElem!_pos instructions i.val (show i.val < instructions.length from i.isLt)] using Option.some.inj atSite
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, aligned, executable, Bool.not_true, word,
    ne_eq, not_true_eq_false]
  rw [getElem!_pos words i.val i.isLt]
  exact decodes

theorem image_after_write64 {base p : BitVec 64} {m : Memory} (v : BitVec 64)
    (loaded : ImageLoaded base m)
    (disjoint : ∀ (i : Fin 7) (j : Fin 4) (k : Fin 8),
      base + offset i + BitVec.ofNat 64 j.val ≠ p + BitVec.ofNat 64 k.val) :
    ImageLoaded base (m.write64 p v) := by
  intro i
  obtain ⟨aligned, executable, word⟩ := loaded i
  have cell (j : Fin 4) := Libp2p.VarintLength.ARM64.write64_outside m p
    (base + offset i + BitVec.ofNat 64 j.val) v (disjoint i j)
  have h0 := cell 0
  have h1 := cell 1
  have h2 := cell 2
  have h3 := cell 3
  change (m.write64 p v).cells (base + offset i + 0#64) = m.cells (base + offset i + 0#64) at h0
  change (m.write64 p v).cells (base + offset i + 1#64) = m.cells (base + offset i + 1#64) at h1
  change (m.write64 p v).cells (base + offset i + 2#64) = m.cells (base + offset i + 2#64) at h2
  change (m.write64 p v).cells (base + offset i + 3#64) = m.cells (base + offset i + 3#64) at h3
  simp only [BitVec.add_zero, BitVec.add_assoc] at h0 h1 h2 h3
  refine ⟨aligned, ?_, ?_⟩
  · simpa [Memory.canExec, Memory.allPerm, Memory.perm, BitVec.add_assoc, h0, h1, h2, h3] using executable
  · simpa [Memory.read32, Memory.read8, BitVec.add_assoc, h0, h1, h2, h3] using word

theorem store_effect (base : BitVec 64) (s : State) (r : Reg) (off : BitVec 64)
    (grant : s.mem.canWrite (s.readReg64 .x1 + off) 8 = true) :
    (program base).evalInst (.str .X64 r (.Offset .x1 off)) s =
      (s.setMem (s.mem.write64 (s.readReg64 .x1 + off) (s.readReg64 r))).advancePC := by
  change (if !s.mem.canWrite (s.readReg64 .x1 + off) 8 then _ else _) = _
  simp [grant, Memory.writeSized]

theorem left_effect (base : BitVec 64) (s : State) :
    (program base).evalInst (.bitfield .W64 .UBFM .x3 .x2 32 31) s =
      (s.writeReg64 .x3 (lowWord (s.readReg64 .x2))).advancePC := by
  rfl

theorem right_effect (base : BitVec 64) (s : State) :
    (program base).evalInst (.bitfield .W64 .UBFM .x2 .x2 32 63) s =
      (s.writeReg64 .x2 (highWord (s.readReg64 .x2))).advancePC := by
  rfl

private theorem disjointFirst {base p : BitVec 64} (h : CodeSeparate base p) :
    ∀ (i : Fin 7) (j : Fin 4) (k : Fin 8),
      base + offset i + BitVec.ofNat 64 j.val ≠ p + BitVec.ofNat 64 k.val :=
  fun i j k => h i j ⟨k, by omega⟩

private theorem disjointSecond {base p : BitVec 64} (h : CodeSeparate base p) :
    ∀ (i : Fin 7) (j : Fin 4) (k : Fin 8),
      base + offset i + BitVec.ofNat 64 j.val ≠ p + 8 + BitVec.ofNat 64 k.val := by
  intro i j k
  simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using h i j ⟨8 + k.val, by omega⟩

private theorem writePermission (m : Memory) (p : BitVec 64) (v : BitVec 64)
    (h : m.canWrite (p + 8) 8 = true) :
    (m.write64 p v).canWrite (p + 8) 8 = true := by
  have cell (i : Fin 8) : (m.write64 p v).cells (p + 8 + BitVec.ofNat 64 i.val) =
      m.cells (p + 8 + BitVec.ofNat 64 i.val) := by
    apply Libp2p.VarintLength.ARM64.write64_outside
    intro j same
    have diff := congrArg (fun x : BitVec 64 => x - p) same
    have eq : BitVec.ofNat 64 (8 + i.val) = BitVec.ofNat 64 j.val := by
      change (p + 8 + BitVec.ofNat 64 i.val) - p = (p + BitVec.ofNat 64 j.val) - p at diff
      rw [BitVec.add_assoc, BitVec.add_comm p, BitVec.add_sub_cancel,
        BitVec.add_comm p, BitVec.add_sub_cancel] at diff
      rw [BitVec.ofNat_add]
      exact diff
    have nat := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_ofNat] at nat
    omega
  have h0 := cell 0
  have h1 := cell 1
  have h2 := cell 2
  have h3 := cell 3
  have h4 := cell 4
  have h5 := cell 5
  have h6 := cell 6
  have h7 := cell 7
  simp only [Fin.val_zero, Fin.val_one] at h0 h1
  change (m.write64 p v).cells (p + 8 + 2#64) = m.cells (p + 8 + 2#64) at h2
  change (m.write64 p v).cells (p + 8 + 3#64) = m.cells (p + 8 + 3#64) at h3
  change (m.write64 p v).cells (p + 8 + 4#64) = m.cells (p + 8 + 4#64) at h4
  change (m.write64 p v).cells (p + 8 + 5#64) = m.cells (p + 8 + 5#64) at h5
  change (m.write64 p v).cells (p + 8 + 6#64) = m.cells (p + 8 + 6#64) at h6
  change (m.write64 p v).cells (p + 8 + 7#64) = m.cells (p + 8 + 7#64) at h7
  simp [BitVec.add_assoc] at h0 h1 h2 h3 h4 h5 h6 h7
  simpa [Memory.canWrite, Memory.allPerm, Memory.perm, BitVec.add_assoc,
    h0, h1, h2, h3, h4, h5, h6, h7] using h

set_option maxHeartbeats 1000000 in
theorem execution {base : BitVec 64} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running) (entry : s.pc = base)
    (readable : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (writable : s.mem.canWrite (s.readReg64 .x1) 8 = true)
    (writableNext : s.mem.canWrite (s.readReg64 .x1 + 8) 8 = true)
    (separate : CodeSeparate base (s.readReg64 .x1)) :
    ∃ final, Retires (program base) s (trace base (s.readReg64 .x0) (s.readReg64 .x1)) final ∧
      final.mem = writeOutput s ∧ final.readReg64 .x0 = 0 ∧ final.pc = s.readReg64 .lr ∧
      ambient final = ambient s ∧
      (∀ i : BitVec 5, i ≠ 0#5 → i ≠ 2#5 → i ≠ 3#5 → final.regs.read i = s.regs.read i) := by
  let n := counter s
  let p := s.readReg64 .x1
  let m := s.mem.write64 p (lowWord n)
  let a := (s.writeReg64 .x2 n).setPC (base + 4)
  let b := (a.writeReg64 .x3 (lowWord n)).setPC (base + 8)
  let c := (b.setMem m).setPC (base + 12)
  let d := (c.writeReg64 .x2 (highWord n)).setPC (base + 16)
  let e := (d.setMem (m.write64 (p + 8) (highWord n))).setPC (base + 20)
  let f := (e.writeReg64 .x0 0).setPC (base + 24)
  let g := f.setPC (s.readReg64 .lr)
  have loaded₁ : ImageLoaded base m := image_after_write64 _ loaded (disjointFirst separate)
  have loaded₂ : ImageLoaded base (m.write64 (p + 8) (highWord n)) :=
    image_after_write64 _ loaded₁ (disjointSecond separate)
  have writable₁ : m.canWrite (p + 8) 8 = true := writePermission _ _ _ writableNext
  have evaluate₀ : (program base).evalInst instructions[0]! s = a := by
    change (program base).evalInst (.ldr .W64 .X64 false .x2 (.Offset .x0 0)) s = a
    have exactLoad : (program base).evalInst (.ldr .W64 .X64 false .x2 (.Offset .x0 0)) s =
        (s.writeReg64 .x2 n).advancePC :=
      Libp2p.VarintLength.ARM64.load_effect base s readable
    rw [exactLoad]
    simp [a, State.advancePC, State.writeReg64, State.setPC, entry, n, counter]
  have evaluate₁ : (program base).evalInst instructions[1]! a = b := by
    change (program base).evalInst (.bitfield .W64 .UBFM .x3 .x2 32 31) a = b
    rw [left_effect]
    simp [a, b, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
      State.advancePC, State.setPC, BitVec.add_assoc]
  have evaluate₂ : (program base).evalInst instructions[2]! b = c := by
    change (program base).evalInst (.str .X64 .x3 (.Offset .x1 0)) b = c
    have permit : b.mem.canWrite (b.readReg64 .x1 + 0) 8 = true := by
      simpa [a, b, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write] using writable
    rw [store_effect _ _ _ _ permit]
    simp [a, b, c, p, m, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
      State.advancePC, State.setPC, State.setMem, BitVec.add_assoc]
  have evaluate₃ : (program base).evalInst instructions[3]! c = d := by
    change (program base).evalInst (.bitfield .W64 .UBFM .x2 .x2 32 63) c = d
    rw [right_effect]
    simp [a, b, c, d, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
      State.advancePC, State.setPC, State.setMem, BitVec.add_assoc]
  have evaluate₄ : (program base).evalInst instructions[4]! d = e := by
    change (program base).evalInst (.str .X64 .x2 (.Offset .x1 8)) d = e
    have permit : d.mem.canWrite (d.readReg64 .x1 + 8) 8 = true := by
      simpa [a, b, c, d, p, State.setPC, State.setMem, State.readReg64, State.writeReg64,
        RegFile.read, RegFile.write] using writable₁
    rw [store_effect _ _ _ _ permit]
    simp [a, b, c, d, e, p, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
      State.advancePC, State.setPC, State.setMem, BitVec.add_assoc]
  have evaluate₅ : (program base).evalInst instructions[5]! e = f := by
    change (program base).evalInst (.moveWide .W64 .MOVZ .x0 0 0) e = f
    change (e.writeReg64 .x0 0).advancePC = f
    simp [e, f, State.writeReg64, State.advancePC, State.setPC, State.setMem, BitVec.add_assoc]
  have evaluate₆ : (program base).evalInst instructions[6]! f = g := by
    change (program base).evalInst (.ret .lr) f = g
    change f.setPC (f.readReg64 .lr) = g
    simp [a, b, c, d, e, f, g, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
      State.setPC, State.setMem]
  refine ⟨g, ?_, rfl, ?_, rfl, rfl, ?_⟩
  · have step1 := fetch_instruction (memory := a.mem) loaded 1
    have step2 := fetch_instruction (memory := b.mem) loaded 2
    have step3 := fetch_instruction (memory := c.mem) loaded₁ 3
    have step4 := fetch_instruction (memory := d.mem) loaded₁ 4
    have step5 := fetch_instruction (memory := e.mem) loaded₂ 5
    have step6 := fetch_instruction (memory := f.mem) loaded₂ 6
    have code0 : (program base).fetchMem s.mem s.pc = some instructions[0]! := by
      rw [entry]
      simpa [offset] using fetch_instruction loaded 0
    have grants0 : accessGranted s instructions[0]! := by
      simpa [instructions, accessGranted, observe, evalAddrMode] using readable
    have grants2 : accessGranted b instructions[2]! := by
      simpa [instructions, accessGranted, observe, evalAddrMode, a, b, State.setPC,
        State.readReg64, State.writeReg64, RegFile.read, RegFile.write] using writable
    have grants4 : accessGranted d instructions[4]! := by
      simpa [instructions, accessGranted, observe, evalAddrMode, a, b, c, d, p, State.setPC,
        State.setMem, State.readReg64, State.writeReg64, RegFile.read, RegFile.write] using writable₁
    have run6 := Retires.next (s := f) (i := instructions[6]!) running step6 (by decide +kernel) (by trivial)
      (evaluate₆.symm ▸ Retires.done g)
    have run5 := Retires.next (s := e) (i := instructions[5]!) running step5 (by decide +kernel) (by trivial)
      (evaluate₅.symm ▸ run6)
    have run4 := Retires.next (s := d) (i := instructions[4]!) running step4 (by decide +kernel) grants4
      (evaluate₄.symm ▸ run5)
    have run3 := Retires.next (s := c) (i := instructions[3]!) running step3 (by decide +kernel) (by trivial)
      (evaluate₃.symm ▸ run4)
    have run2 := Retires.next (s := b) (i := instructions[2]!) running step2 (by decide +kernel) grants2
      (evaluate₂.symm ▸ run3)
    have run1 := Retires.next (s := a) (i := instructions[1]!) running step1 (by decide +kernel) (by trivial)
      (evaluate₁.symm ▸ run2)
    have run0 := Retires.next running code0 (by decide +kernel) grants0 (evaluate₀.symm ▸ run1)
    simp only [evaluate₀, evaluate₁, evaluate₂, evaluate₃, evaluate₄, evaluate₅, evaluate₆] at run0
    simpa [trace, observe, instructions, evalAddrMode, entry, a, b, c, d, e, f,
      State.setPC, State.setMem, State.readReg64, State.writeReg64, RegFile.read, RegFile.write] using run0
  · simp [a, b, c, d, e, f, g, State.readReg64, State.writeReg64, RegFile.read,
      RegFile.write, State.setPC, State.setMem]
  · intro i not0 not2 not3
    simp [a, b, c, d, e, f, g, State.writeReg64, RegFile.read,
      RegFile.write, State.setPC, State.setMem, not0, not2, not3]

end Libp2p.NoiseNonce.ARM64
