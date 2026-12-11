import Proofs.ShellSockaddrARM64Memory
import Proofs.ShellSockaddrARM64Steps

namespace Libp2p.ShellSockaddr.ARM64

open Arm64
open Libp2p.ShellRoom (InBytes)
open Libp2p.VarintLength.ARM64 (ambient compareFlags)
open Libp2p.ShellRoom.ARM64 (read_write_gpr read_advance read_flags read_setPC read_setMem)

def OutputBytes (s : State) (p : Addr) : Prop :=
  InBytes p (s.readReg64 .x1) 32 ∨ InBytes p (s.readReg64 .x2) 8

structure Stable (s t : State) : Prop where
  memory : Frame s.mem t.mem (OutputBytes s)
  running : t.status = s.status
  sp : t.sp = s.sp
  reg : ∀ i : BitVec 5, i ∉ [9#5, 10#5, 11#5, 12#5] → t.readReg64 (.gpr i) = s.readReg64 (.gpr i)
  environment : ambient t = ambient s

theorem Stable.refl (s : State) : Stable s s :=
  ⟨Frame.refl _ _, rfl, rfl, fun _ _ => rfl, rfl⟩

theorem Stable.advance {s t : State} (h : Stable s t) : Stable s t.advancePC :=
  ⟨h.memory, h.running, h.sp, h.reg, h.environment⟩

theorem Stable.flags {s t : State} (h : Stable s t) (f : PState) : Stable s (t.setPState f) :=
  ⟨h.memory, h.running, h.sp, h.reg, h.environment⟩

theorem Stable.jump {s t : State} (h : Stable s t) (a : Addr) : Stable s (t.setPC a) :=
  ⟨h.memory, h.running, h.sp, h.reg, h.environment⟩

theorem Stable.writeReg {s t : State} (h : Stable s t) (r : BitVec 5) (value : Addr)
    (scratch : r ∈ [9#5, 10#5, 11#5, 12#5]) : Stable s (t.writeReg64 (.gpr r) value) := by
  refine ⟨h.memory, h.running, h.sp, ?_, h.environment⟩
  intro i kept
  have different : r ≠ i := fun eq => kept (eq ▸ scratch)
  simp only [read_write_gpr, different, false_and, if_false, h.reg i kept]

theorem Stable.storeMem {s t : State} (h : Stable s t) (m : Memory)
    (frame : Frame t.mem m (OutputBytes s)) : Stable s (t.setMem m) :=
  ⟨h.memory.trans frame, h.running, h.sp, h.reg, h.environment⟩

theorem Stable.readGrant {layout : Layout} {base : Addr} {s t : State}
    (e : Entry layout base s) (h : Stable s t) (off width : Nat) (fits : off + width ≤ 32) :
    t.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 off) width = true := by
  let span := covers_offset (s.readReg64 .x0) off width 32 fits
  rw [h.memory.canRead]
  · exact read_subrange e.inputRead span
  · intro i hit
    have inside := span i
    exact hit.elim (fun a => e.nativeInput _ a inside) (fun a => e.lengthInput _ a inside)

theorem Stable.readWord {layout : Layout} {base : Addr} {s t : State}
    (e : Entry layout base s) (h : Stable s t) (off : Nat) (fits : off + 8 ≤ 32) :
    t.mem.read64 (s.readReg64 .x0 + BitVec.ofNat 64 off) =
      s.mem.read64 (s.readReg64 .x0 + BitVec.ofNat 64 off) := by
  apply h.memory.read64
  intro i hit
  have inside := covers_offset (s.readReg64 .x0) off 8 32 fits i
  exact hit.elim (fun a => e.nativeInput _ a inside) (fun a => e.lengthInput _ a inside)

theorem Stable.readHalfWord {layout : Layout} {base : Addr} {s t : State}
    (e : Entry layout base s) (h : Stable s t) :
    t.mem.read32 (s.readReg64 .x0 + 16#64) = s.mem.read32 (s.readReg64 .x0 + 16#64) := by
  apply h.memory.read32
  intro i hit
  have inside := covers_offset (s.readReg64 .x0) 16 4 32 (by decide) i
  exact hit.elim (fun a => e.nativeInput _ a inside) (fun a => e.lengthInput _ a inside)

theorem Stable.nativeGrant {layout : Layout} {base : Addr} {s t : State}
    (e : Entry layout base s) (h : Stable s t) (off width : Nat) (fits : off + width ≤ 32) :
    t.mem.canWrite (s.readReg64 .x1 + BitVec.ofNat 64 off) width = true := by
  rw [h.memory.canWrite]
  exact write_subrange e.nativeWrite (covers_offset _ off width 32 fits)

theorem Stable.lengthGrant {layout : Layout} {base : Addr} {s t : State}
    (e : Entry layout base s) (h : Stable s t) :
    t.mem.canWrite (s.readReg64 .x2) 8 = true := by rw [h.memory.canWrite, e.lengthWrite]

theorem Stable.loaded {layout : Layout} {base : Addr} {s t : State}
    (e : Entry layout base s) (h : Stable s t) : HasImage layout base t.mem := by
  intro i
  obtain ⟨align, execute, word⟩ := e.loaded i
  refine ⟨align, (h.memory.canExec _ _).trans execute, ?_⟩
  rw [← word]
  apply h.memory.read32
  intro j hit
  have fits : 4 * i.val + 4 ≤ 100 := by have small : i.val < 25 := i.isLt; omega
  have inside := covers_offset base (4 * i.val) 4 100 fits j
  exact hit.elim (fun a => e.nativeCode _ a inside) (fun a => e.lengthCode _ a inside)

theorem nativeStore {s t : State} (off : Nat) (w : MemWidth) (val : Addr) (fits : off + w.bytes ≤ 32) :
    Frame t.mem (t.mem.writeSized w (s.readReg64 .x1 + BitVec.ofNat 64 off) val) (OutputBytes s) :=
  frame_write w _ _ (fun i => Or.inl (covers_offset _ off w.bytes 32 fits i))

theorem lengthStore {s t : State} (val : Addr) :
    Frame t.mem (t.mem.write64 (s.readReg64 .x2) val) (OutputBytes s) := by
  apply frame_write .X64
  intro i
  exact Or.inr ⟨i, rfl⟩

theorem observedStep {layout : Layout} {base : Addr} {s t u : State}
    (e : Entry layout base s) (h : Stable s t) (i : Nat) (bound : i < (words layout).length)
    (pc : t.pc = base + BitVec.ofNat 64 (4 * i))
    (granted : accessGranted t (instructions layout)[i]!)
    (value : (program layout base).evalInst (instructions layout)[i]! t = u)
    (event : observe t (instructions layout)[i]! =
      eventAt base (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2) i) :
    ObservedStep layout (program layout base) t u
      (eventAt base (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2) i) := by
  rw [← value, ← event]
  apply ObservedStep.exec (h.running.trans e.running)
  · rw [pc, fetch_instruction (h.loaded e) ⟨i, bound⟩]
    exact congrArg some (getElem!_pos (instructions layout) i bound).symm
  · rw [getElem!_pos (instructions layout) i bound]
    exact List.getElem_mem _
  · exact granted

theorem Stable.input {s t : State} (h : Stable s t) : t.readReg64 .x0 = s.readReg64 .x0 :=
  h.reg 0 (by decide)

theorem Stable.native {s t : State} (h : Stable s t) : t.readReg64 .x1 = s.readReg64 .x1 :=
  h.reg 1 (by decide)

theorem Stable.length {s t : State} (h : Stable s t) : t.readReg64 .x2 = s.readReg64 .x2 :=
  h.reg 2 (by decide)

theorem Stable.link {s t : State} (h : Stable s t) : t.readReg64 .lr = s.readReg64 .lr :=
  h.reg 30 (by decide)

theorem Retires.append {layout : Layout} {p : Program} {s t u : State} {a b : List Access}
    (left : Retires layout p a s t) (right : Retires layout p b t u) :
    Retires layout p (a ++ b) s u := by
  induction left with
  | done => exact right
  | next one _ ih => exact .next one (ih right)

theorem pairNative {s t : State} (off : Nat) (x y : Addr) (fits : off + 16 ≤ 32) :
    Frame t.mem ((t.mem.write64 (s.readReg64 .x1 + BitVec.ofNat 64 off) x).write64
      (s.readReg64 .x1 + BitVec.ofNat 64 off + 8) y) (OutputBytes s) := by
  have first := nativeStore (s := s) (t := t) off .X64 x (by change off + 8 ≤ 32; omega)
  have next := nativeStore (s := s)
    (t := t.setMem (t.mem.write64 (s.readReg64 .x1 + BitVec.ofNat 64 off) x))
    (off + 8) .X64 y (by change (off + 8) + 8 ≤ 32; omega)
  simpa only [Memory.writeSized, State.setMem, BitVec.ofNat_add, BitVec.add_assoc] using first.trans next

theorem read_cast (w : Addr) : ((w.setWidth 32).setWidth 64).setWidth 32 = w.setWidth 32 := by
  simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]

theorem family_cast (w : BitVec 16) : (w.setWidth 64).setWidth 16 = w := by
  simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 16 ≤ 64), BitVec.setWidth_eq]

def traceEvents (base : Addr) (s : State) (indices : List Nat) : List Access :=
  indices.map (eventAt base (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2))


end Libp2p.ShellSockaddr.ARM64
