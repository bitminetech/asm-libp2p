import Proofs.ShellSockaddrX86_64Steps
import Requirements.ShellAddressX86_64
import Proofs.VarintLengthX86_64Concurrency

namespace Libp2p.ShellAddress.X86_64
open X86
open ShellSockaddr (Layout)
open Libp2p.ShellRoom (InBytes)
open Libp2p.VarintLength.X86_64 (ambient may_readN writeN_outside)

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

def Frame (s t : Cpu) : Prop := ∀ a, ¬ Output s a → t.mem.read a = s.mem.read a

structure Stable (s t : Cpu) : Prop where
  frame : Frame s t
  running : t.ms = none
  reg : ∀ r : GPR, r ∉ ([.rax, .rcx, .r8, .r9] : List GPR) → t.regs.get r = s.regs.get r
  environment : ambient t = ambient s
  oracleBits : t.oracle.bits = s.oracle.bits

theorem Stable.start {layout : Layout} {base : Val} {s : Cpu}
    (entry : Entry layout base s) : Stable s s :=
  ⟨fun _ _ => rfl, entry.running, fun _ _ => rfl, rfl, rfl⟩

theorem Stable.input {s t : Cpu} (h : Stable s t) : t.regs.rdi = s.regs.rdi := h.reg .rdi (by simp)
theorem Stable.length {s t : Cpu} (h : Stable s t) : t.regs.rsi = s.regs.rsi := h.reg .rsi (by simp)
theorem Stable.output {s t : Cpu} (h : Stable s t) : t.regs.rdx = s.regs.rdx := h.reg .rdx (by simp)
theorem Stable.stack {s t : Cpu} (h : Stable s t) : t.regs.rsp = s.regs.rsp := h.reg .rsp (by simp)

theorem Stable.movePC {s t : Cpu} (h : Stable s t) (pc : Val) : Stable s (t.setRip pc) :=
  ⟨h.frame, h.running, h.reg, h.environment, h.oracleBits⟩

theorem Stable.setReg {s t : Cpu} (h : Stable s t) (size : Size) (r : GPR) (v : Val)
    (scratch : r ∈ ([.rax, .rcx, .r8, .r9] : List GPR)) : Stable s (t.setReg size r v) := by
  refine ⟨h.frame, h.running, ?_, h.environment, h.oracleBits⟩
  intro q keep
  have distinct : r ≠ q := fun same => keep (same ▸ scratch)
  simpa [Cpu.getReg] using (Cpu.getReg_setReg_ne t size .q r q v distinct).trans (by simpa [Cpu.getReg] using h.reg q keep : t.getReg .q q = s.getReg .q q)

theorem Stable.setFlags {s t : Cpu} (h : Stable s t) (flags : Flags) : Stable s (t.setFlags flags) :=
  ⟨h.frame, h.running, h.reg, h.environment, h.oracleBits⟩

theorem Stable.oracle {s t : Cpu} (h : Stable s t) : Stable s t.undefBit.2 :=
  ⟨h.frame, h.running, h.reg, h.environment, h.oracleBits⟩

theorem spanWithin (p : Val) (off n full : Nat) (fit : off + n ≤ full) :
    ∀ i < n, InBytes (p + BitVec.ofNat 64 off + BitVec.ofNat 64 i) p full := by
  intro i bound
  exact ⟨⟨off + i, by omega⟩, by rw [BitVec.ofNat_add, BitVec.add_assoc]⟩

theorem Stable.store {s t : Cpu} (h : Stable s t) (size : Size) (p v : Val)
    (grant : ∀ i < size.bytes, Output s (p + BitVec.ofNat 64 i)) :
    Stable s {t with mem := t.mem.writeSize size p v} := by
  refine ⟨?_, h.running, h.reg, h.environment, h.oracleBits⟩
  intro a outside
  change (t.mem.writeSize size p v).read a = _
  rw [Mem.writeSize, writeN_outside t.mem p a v size.bytes (fun j inside hit => outside (hit ▸ grant j inside))]
  exact h.frame a outside

theorem Stable.load {layout : Layout} {base : Val} {s t : Cpu} (h : Stable s t)
    (entry : Entry layout base s) (size : Size) (off : Nat) (fit : off + size.bytes ≤ nativeExtent s) :
    t.mem.readSize size (s.regs.rdi + BitVec.ofNat 64 off) =
      s.mem.readSize size (s.regs.rdi + BitVec.ofNat 64 off) := by
  apply may_readN
  intro i inside
  exact h.frame _ (fun changed => entry.owned _ changed (.inl (spanWithin _ _ _ _ fit i inside)))

theorem Stable.returnWord {layout : Layout} {base : Val} {s t : Cpu} (h : Stable s t)
    (entry : Entry layout base s) :
    t.mem.readSize .q t.regs.rsp = s.mem.readSize .q s.regs.rsp := by
  rw [h.stack]
  apply may_readN
  intro i inside
  exact h.frame _ (fun changed => entry.owned _ changed (.inr (.inr (.inl ⟨⟨i, inside⟩, rfl⟩))))

theorem Stable.loaded {layout : Layout} {base : Val} {s t : Cpu} (h : Stable s t)
    (entry : Entry layout base s) : ImageLoaded layout base t.mem := by
  unfold ImageLoaded at *
  rw [← entry.loaded]
  unfold memoryImage
  apply List.map_congr_left
  intro i member
  rw [h.frame _ (fun changed => entry.owned _ changed (.inr (.inr (.inr ⟨⟨i, List.mem_range.mp member⟩, rfl⟩))))]

theorem Retires.append {layout : Layout} {base : Val} {s t u : Cpu} {a b : List Event}
    (left : Retires layout base a s t) (right : Retires layout base b t u) :
    Retires layout base (a ++ b) s u := by
  induction left with
  | done => exact right
  | next one _ ih => exact .next one (ih right)


def sitePC (layout : Layout) (base : Val) (i : Nat) : Val :=
  base + BitVec.ofNat 64 (offsets layout)[i]!

theorem offsetBound (layout : Layout) : (offsets layout).length = 35 := by cases layout <;> rfl

theorem instructionBound (layout : Layout) : (instructions layout).length = 35 := by cases layout <;> rfl

private theorem siteObservation {layout : Layout} {base : Val} {s t : Cpu}
    (h : Stable s t) (i : Fin 35) (pc : t.rip = sitePC layout base i.val) :
    observation t (instructions layout)[i.val]! =
      eventAt layout base s.regs.rdi s.regs.rsi s.regs.rdx s.regs.rsp i.val := by
  obtain ⟨i, bound⟩ := i
  have listed : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 := by omega
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    cases layout <;>
      simp [observation, instructions, sites, offsets, sitePC, isMac, eventAt, pc, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, input, lengthOp, output, Ea.addr, Ea.offset, Regs.get,
        Size.bytes, h.input, h.length, h.output, h.stack]

def Site (layout : Layout) (base : Val) (s t u : Cpu) (i : Fin 35) : Prop :=
  ObservedStep layout base t u (eventAt layout base s.regs.rdi s.regs.rsi s.regs.rdx s.regs.rsp i.val)

theorem onSite {layout : Layout} {base : Val} {s t u : Cpu}
    (entry : Entry layout base s) (h : Stable s t) (i : Fin 35)
    (pc : t.rip = sitePC layout base i.val)
    (result : step (instructions layout)[i.val]! t = u) : Site layout base s t u i := by
  have bound : i.val < (offsets layout).length := by rw [offsetBound]; exact i.isLt
  have ibound : i.val < (instructions layout).length := by rw [instructionBound]; exact i.isLt
  have fetch := fetch_site layout base t i.val bound (h.loaded entry) (by
    simpa [sitePC, getElem!_pos, bound] using pc)
  unfold Site
  rw [← result, ← siteObservation h i pc]
  exact .exec h.running fetch (by rw [getElem!_pos (instructions layout) i.val ibound]; exact List.getElem_mem _)

def Traverses (layout : Layout) (base : Val) (s : Cpu) (indices : List Nat) (t u : Cpu) : Prop :=
  Retires layout base (traceEvents layout base s indices) t u

theorem Traverses.nil (layout : Layout) (base : Val) (s t : Cpu) :
    Traverses layout base s [] t t := .done _

theorem Traverses.cons {layout : Layout} {base : Val} {s t u f : Cpu}
    {i : Fin 35} {indices : List Nat} (step : Site layout base s t u i)
    (rest : Traverses layout base s indices u f) :
    Traverses layout base s (i.val :: indices) t f := .next step rest

theorem Traverses.append {layout : Layout} {base : Val} {s t u f : Cpu} {xs ys : List Nat}
    (left : Traverses layout base s xs t u) (right : Traverses layout base s ys u f) :
    Traverses layout base s (xs ++ ys) t f := by
  unfold Traverses traceEvents
  rw [List.map_append]
  exact Retires.append left right

theorem afterPC (base : Val) (s : Cpu) (off width : Nat)
    (pc : s.rip = base + BitVec.ofNat 64 off) :
    s.rip + BitVec.ofNat 64 width = base + BitVec.ofNat 64 (off + width) := by
  rw [pc, BitVec.ofNat_add, BitVec.add_assoc]

end Libp2p.ShellAddress.X86_64
