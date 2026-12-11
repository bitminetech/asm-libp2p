import Proofs.ShellSockaddrX86_64Steps
import Proofs.VarintLengthX86_64Concurrency

namespace Libp2p.ShellSockaddr.X86_64
open X86
open Libp2p.ShellRoom (InBytes)
open Libp2p.VarintLength.X86_64 (ambient may_readN writeN_outside)

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

def Frame (s t : Cpu) : Prop := ∀ a, ¬ Output s a → t.mem.read a = s.mem.read a

structure Stable (s t : Cpu) : Prop where
  frame : Frame s t
  running : t.ms = none
  reg : ∀ r : GPR, r ∉ ([.rax, .rcx, .r8] : List GPR) → t.regs.get r = s.regs.get r
  environment : ambient t = ambient s
  oracleBits : t.oracle.bits = s.oracle.bits

theorem Stable.start {layout : Layout} {base : Val} {s : Cpu}
    (entry : Entry layout base s) : Stable s s :=
  ⟨fun _ _ => rfl, entry.running, fun _ _ => rfl, rfl, rfl⟩

theorem Stable.input {s t : Cpu} (h : Stable s t) : t.regs.rdi = s.regs.rdi := h.reg .rdi (by simp)
theorem Stable.native {s t : Cpu} (h : Stable s t) : t.regs.rsi = s.regs.rsi := h.reg .rsi (by simp)
theorem Stable.length {s t : Cpu} (h : Stable s t) : t.regs.rdx = s.regs.rdx := h.reg .rdx (by simp)
theorem Stable.stack {s t : Cpu} (h : Stable s t) : t.regs.rsp = s.regs.rsp := h.reg .rsp (by simp)

theorem Stable.movePC {s t : Cpu} (h : Stable s t) (pc : Val) : Stable s (t.setRip pc) :=
  ⟨h.frame, h.running, h.reg, h.environment, h.oracleBits⟩

theorem Stable.setReg {s t : Cpu} (h : Stable s t) (size : Size) (r : GPR) (v : Val)
    (scratch : r ∈ ([.rax, .rcx, .r8] : List GPR)) : Stable s (t.setReg size r v) := by
  refine ⟨h.frame, h.running, ?_, h.environment, h.oracleBits⟩
  intro q keep
  have distinct : r ≠ q := fun same => keep (same ▸ scratch)
  simpa [Cpu.getReg] using (Cpu.getReg_setReg_ne t size .q r q v distinct).trans (by simpa [Cpu.getReg] using h.reg q keep : t.getReg .q q = s.getReg .q q)

theorem Stable.setFlags {s t : Cpu} (h : Stable s t) (flags : Flags) : Stable s (t.setFlags flags) :=
  ⟨h.frame, h.running, h.reg, h.environment, h.oracleBits⟩

theorem Stable.oracle {s t : Cpu} (h : Stable s t) : Stable s t.undefBit.2 :=
  ⟨h.frame, h.running, h.reg, h.environment, h.oracleBits⟩

theorem Stable.rotate {s t : Cpu} (h : Stable s t) : Stable s (rotatedPort t) := by
  obtain ⟨regs, _, mem, running, env, bits⟩ := rotate_facts t h.running
  refine ⟨?_, running, ?_, env.trans h.environment, bits.trans h.oracleBits⟩
  · intro a outside
    rw [mem]
    exact h.frame a outside
  · intro r kept
    have same := h.reg r kept
    rw [regs]
    cases r <;> simp [Regs.set, Regs.get] at kept same ⊢ <;> first | contradiction | exact same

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
    (entry : Entry layout base s) (size : Size) (off : Nat) (fit : off + size.bytes ≤ 32) :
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
  exact h.frame _ (fun changed => entry.owned _ changed (.inr (.inl ⟨⟨i, inside⟩, rfl⟩)))

theorem Stable.loaded {layout : Layout} {base : Val} {s t : Cpu} (h : Stable s t)
    (entry : Entry layout base s) : ImageLoaded layout base t.mem := by
  unfold ImageLoaded at *
  rw [← entry.loaded]
  unfold memoryImage
  apply List.map_congr_left
  intro i member
  rw [h.frame _ (fun changed => entry.owned _ changed (.inr (.inr ⟨⟨i, List.mem_range.mp member⟩, rfl⟩)))]

theorem Retires.append {layout : Layout} {base : Val} {s t u : Cpu} {a b : List Event}
    (left : Retires layout base a s t) (right : Retires layout base b t u) :
    Retires layout base (a ++ b) s u := by
  induction left with
  | done => exact right
  | next one _ ih => exact .next one (ih right)

private theorem siteObservation {layout : Layout} {base : Val} {s t : Cpu}
    (h : Stable s t) (i : Fin 26) (pc : t.rip = base + BitVec.ofNat 64 offsets[i.val]) :
    observation t (instructions layout)[i.val]! =
      eventAt base s.regs.rdi s.regs.rsi s.regs.rdx s.regs.rsp i.val := by
  have listed : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨
      i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11 ∨
      i.val = 12 ∨ i.val = 13 ∨ i.val = 14 ∨ i.val = 15 ∨ i.val = 16 ∨ i.val = 17 ∨
      i.val = 18 ∨ i.val = 19 ∨ i.val = 20 ∨ i.val = 21 ∨ i.val = 22 ∨ i.val = 23 ∨
      i.val = 24 ∨ i.val = 25 := by have := i.isLt; omega
  obtain ⟨i, bound⟩ := i
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [observation, instructions, sites, offsets, eventAt, pc, YamuxHeader.X86_64.candidateDataAccess,
      YamuxHeader.X86_64.operandAccess, fromAddress, toAddress, toLength, Ea.addr, Ea.offset, Regs.get,
      Size.bytes, h.input, h.native, h.length, h.stack]

theorem onSite {layout : Layout} {base : Val} {s t u : Cpu}
    (entry : Entry layout base s) (h : Stable s t) (i : Fin 26)
    (pc : t.rip = base + BitVec.ofNat 64 offsets[i.val])
    (result : step (instructions layout)[i.val]! t = u) :
    ObservedStep layout base t u (eventAt base s.regs.rdi s.regs.rsi s.regs.rdx s.regs.rsp i.val) := by
  rw [← result, ← siteObservation h i pc]
  exact .exec h.running (fetch_site layout base t i.val i.isLt (h.loaded entry) pc)
    (by rw [getElem!_pos (instructions layout) i.val (show i.val < (instructions layout).length from i.isLt)]
        exact List.getElem_mem _)

theorem afterPC (base : Val) (s : Cpu) (off width : Nat)
    (pc : s.rip = base + BitVec.ofNat 64 off) :
    s.rip + BitVec.ofNat 64 width = base + BitVec.ofNat 64 (off + width) := by
  rw [pc, BitVec.ofNat_add, BitVec.add_assoc]

end Libp2p.ShellSockaddr.X86_64
