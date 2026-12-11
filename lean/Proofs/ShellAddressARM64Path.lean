import Proofs.ShellAddressARM64Steps
import Proofs.ShellSockaddrARM64Memory

namespace Libp2p.ShellAddress.ARM64
open Arm64
open ShellSockaddr (Layout)
open ShellSockaddr.ARM64 (Addr Access Frame observe accessGranted covers_offset read_subrange write_subrange frame_write)
open ShellRoom (InBytes)
open ShellRoom.ARM64 (read_write_gpr read_advance read_flags read_setPC read_setMem)
open VarintLength.ARM64 (ambient)
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def OutputBytes (s : State) (a : Addr) : Prop := InBytes a (s.readReg64 .x2) 32

def Scratch (r : BitVec 5) : Prop := r ∈ [0#5, 9#5, 10#5, 11#5, 12#5, 13#5]
instance (r : BitVec 5) : Decidable (Scratch r) := inferInstanceAs (Decidable (r ∈ _))

structure Stable (s t : State) : Prop where
  memory : Frame s.mem t.mem (OutputBytes s)
  running : t.status = s.status
  sp : t.sp = s.sp
  reg : ∀ r : BitVec 5, ¬ Scratch r → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)
  environment : ambient t = ambient s

theorem Stable.refl (s : State) : Stable s s :=
  ⟨Frame.refl _ _, rfl, rfl, fun _ _ => rfl, rfl⟩

theorem Stable.advance {s t : State} (h : Stable s t) : Stable s t.advancePC :=
  ⟨h.memory, h.running, h.sp, h.reg, h.environment⟩

theorem Stable.flags {s t : State} (h : Stable s t) (f : PState) : Stable s (t.setPState f) :=
  ⟨h.memory, h.running, h.sp, h.reg, h.environment⟩

theorem Stable.jump {s t : State} (h : Stable s t) (a : Addr) : Stable s (t.setPC a) :=
  ⟨h.memory, h.running, h.sp, h.reg, h.environment⟩

theorem Stable.writeReg {s t : State} (h : Stable s t) (r : BitVec 5) (bits : Addr)
    (scratch : Scratch r) : Stable s (t.writeReg64 (.gpr r) bits) := by
  refine ⟨h.memory, h.running, h.sp, ?_, h.environment⟩
  intro i kept
  have different : r ≠ i := fun eq => kept (eq ▸ scratch)
  simp only [read_write_gpr, different, false_and, if_false, h.reg i kept]

theorem Stable.store {s t : State} (h : Stable s t) (m : Memory)
    (f : Frame t.mem m (OutputBytes s)) : Stable s (t.setMem m) :=
  ⟨h.memory.trans f, h.running, h.sp, h.reg, h.environment⟩

theorem Stable.output {s t : State} (h : Stable s t) : t.readReg64 .x2 = s.readReg64 .x2 := h.reg 2 (by decide)
theorem Stable.length {s t : State} (h : Stable s t) : t.readReg64 .x1 = s.readReg64 .x1 := h.reg 1 (by decide)
theorem Stable.link {s t : State} (h : Stable s t) : t.readReg64 .lr = s.readReg64 .lr := h.reg 30 (by decide)

theorem Stable.loaded {layout : Layout} {base : Addr} {s t : State}
    (e : Entry layout base s) (h : Stable s t) : HasImage layout base t.mem := by
  intro i
  obtain ⟨align, execute, word⟩ := e.loaded i
  refine ⟨align, (h.memory.canExec _ _).trans execute, ?_⟩
  rw [← word]
  apply h.memory.read32
  intro j hit
  have fits : 4 * i.val + 4 ≤ 132 := by have small : i.val < 33 := i.isLt; omega
  exact e.outputCode _ hit (covers_offset base (4 * i.val) 4 132 fits j)

theorem writeOwned {s t : State} (off : Nat) (bits : Addr) (fits : off + 8 ≤ 32) :
    Frame t.mem (t.mem.write64 (s.readReg64 .x2 + BitVec.ofNat 64 off) bits) (OutputBytes s) :=
  frame_write .X64 _ _ (covers_offset _ off 8 32 fits)

theorem Stable.readGrant {layout : Layout} {base : Addr} {s t : State}
    (e : Entry layout base s) (h : Stable s t) (off n : Nat) (fits : off + n ≤ nativeExtent s) :
    t.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 off) n = true := by
  let span := covers_offset (s.readReg64 .x0) off n (nativeExtent s) fits
  rw [h.memory.canRead]
  · exact read_subrange e.sourceRead span
  · intro i hit
    exact e.outputSource _ hit (span i)

theorem Stable.lengthGrant {layout : Layout} {base : Addr} {s t : State}
    (e : Entry layout base s) (h : Stable s t) :
    t.mem.canRead (s.readReg64 .x1) 4 = true := by
  rw [h.memory.canRead]
  · exact e.extentRead
  · intro i hit
    exact e.outputLength _ hit ⟨i, rfl⟩

theorem Stable.writeGrant {layout : Layout} {base : Addr} {s t : State}
    (e : Entry layout base s) (h : Stable s t) (off n : Nat) (fits : off + n ≤ 32) :
    t.mem.canWrite (s.readReg64 .x2 + BitVec.ofNat 64 off) n = true := by
  rw [h.memory.canWrite]
  exact write_subrange e.outputWrite (covers_offset _ off n 32 fits)

theorem nextPC (base : Addr) (t : State) (i : Nat)
    (pc : t.pc = base + BitVec.ofNat 64 (4 * i)) :
    t.advancePC.pc = base + BitVec.ofNat 64 (4 * (i + 1)) := by
  change t.pc + 4 = _
  rw [pc, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
  rfl

def inst (layout : Layout) (i : Fin 33) : Instr := (instructions layout)[i.val]'i.isLt

def Site (layout : Layout) (base : Addr) (s t u : State) (i : Fin 33) : Prop :=
  ObservedStep layout (program layout base) t u
    (eventAt base (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2) i.val)

theorem onSite {layout : Layout} {base : Addr} {s t u : State}
    (e : Entry layout base s) (h : Stable s t) (i : Fin 33)
    (pc : t.pc = base + BitVec.ofNat 64 (4 * i.val))
    (grant : accessGranted t (inst layout i))
    (value : (program layout base).evalInst (inst layout i) t = u)
    (event : observe t (inst layout i) = eventAt base (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2) i.val) :
    Site layout base s t u i := by
  unfold Site
  rw [← event, ← value]
  apply ObservedStep.exec (h.running.trans e.running) ?_ (List.getElem_mem _) grant
  rw [pc]
  exact fetch_instruction (h.loaded e) i

def Traverses (layout : Layout) (base : Addr) (s : State) (indices : List Nat) (t u : State) : Prop :=
  Retires layout (program layout base) (traceEvents base s indices) t u

theorem Traverses.nil (layout : Layout) (base : Addr) (s t : State) :
    Traverses layout base s [] t t := .done _

theorem Traverses.cons {layout : Layout} {base : Addr} {s t u f : State}
    {i : Fin 33} {indices : List Nat} (step : Site layout base s t u i)
    (rest : Traverses layout base s indices u f) :
    Traverses layout base s (i.val :: indices) t f := .next step rest

theorem traverses_append_event {layout : Layout} {base : Addr} {a b c : State} {xs ys : List Access}
    (left : Retires layout (program layout base) xs a b) (right : Retires layout (program layout base) ys b c) :
    Retires layout (program layout base) (xs ++ ys) a c := by
  induction left with
  | done => exact right
  | next step _ ih => exact .next step (ih right)

theorem Traverses.append {layout : Layout} {base : Addr} {s t u f : State} {xs ys : List Nat}
    (left : Traverses layout base s xs t u) (right : Traverses layout base s ys u f) :
    Traverses layout base s (xs ++ ys) t f := by
  unfold Traverses traceEvents
  rw [List.map_append]
  exact traverses_append_event left right

end Libp2p.ShellAddress.ARM64
