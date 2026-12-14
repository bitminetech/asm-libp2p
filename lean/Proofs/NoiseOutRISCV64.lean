import Proofs.NoiseOutRISCV64Support
import Proofs.NoiseOutRISCV64Scalar

namespace Libp2p.NoiseOut.RISCV64
set_option maxRecDepth 7000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchWord patchWord_mem_congr aligned_offset)
open Libp2p.ShellSize.RISCV64 (executeScalar execute_addi execute_lui)

inductive Segment (c : Call) (p : Placement) : Machine → List Observation → Machine → Prop
  | done (s) : Segment c p s [] s
  | next {s t f : Machine} {event : Observation} {rest : List Observation}
      (step : ∀ writes, (∀ w ∈ writes, PeerSafe c p w.1) →
        Step c.base c.stop event (VarintLength.RISCV64.applyPeerWrites s writes)
          (VarintLength.RISCV64.applyPeerWrites t writes))
      (tail : Segment c p t rest f) :
      Segment c p s (event :: rest) f

private theorem Segment.trans {c : Call} {p : Placement} {s t f : Machine} {a b : List Observation}
    (front : Segment c p s a t) (rest : Segment c p t b f) : Segment c p s (a ++ b) f := by
  induction front with
  | done => exact rest
  | next step _ ih => exact .next step (ih rest)

private theorem Segment.close {c : Call} {p : Placement} {s t : Machine} {a : List Observation}
    (front : Segment c p s a t) (returned : t.regs.get? .PC = some c.stop) :
    ClosedExecution c.base c.stop (PeerSafe c p) s a t := by
  induction front with
  | done => exact .done _ returned
  | next step _ ih => exact .next step (ih returned)

private theorem closedEvent {c : Call} {p : Placement} {s t : Machine} {site : Fin 16}
    (step : ClosedSingle c p site s t) (observed : observe c.base (siteAt site) s = eventAt c site) :
    Segment c p s [eventAt c site] t := by
  rw [← observed]
  exact .next step (.done t)

private theorem pc_after {base : Address} (i j : Fin 16) (t : Machine)
    (r : Register) (v : RegisterType r)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    (writeAdvanced base i t r v).regs.get? .PC = some (sitePC base j) := by
  rw [← next_pc base i j adjacent]
  exact read_put _ _ _

private theorem fallAfter {base : Address} (i j : Fin 16) (t : Machine)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    (fallthrough base i t).regs.get? .PC = some (sitePC base j) := by
  rw [← next_pc base i j adjacent]
  exact read_put _ _ _

private theorem readFall (base : Address) (i : Fin 16) (t : Machine)
    (r : Register) (pc : .PC ≠ r) (next : .nextPC ≠ r) :
    (fallthrough base i t).regs.get? r = t.regs.get? r := by
  simp only [fallthrough, prepared, read_put_other _ _ _ _ (Ne.symm pc),
    read_put_other _ _ _ _ (Ne.symm next)]

private theorem readR10 (m : Machine) (value : Address) (known : m.regs.get? .x10 = some value) :
    (rX_bits (.Regidx 10)).run m = .ok value m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x10 _ known] <;>
    exact run_read m .x10 _ known

private theorem readR11 (m : Machine) (value : Address) (known : m.regs.get? .x11 = some value) :
    (rX_bits (.Regidx 11)).run m = .ok value m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x11 _ known] <;>
    exact run_read m .x11 _ known

private theorem readR12 (m : Machine) (value : Address) (known : m.regs.get? .x12 = some value) :
    (rX_bits (.Regidx 12)).run m = .ok value m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x12 _ known] <;>
    exact run_read m .x12 _ known

private theorem readR13 (m : Machine) (value : Address) (known : m.regs.get? .x13 = some value) :
    (rX_bits (.Regidx 13)).run m = .ok value m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x13 _ known] <;>
    exact run_read m .x13 _ known

private theorem readR14 (m : Machine) (value : Address) (known : m.regs.get? .x14 = some value) :
    (rX_bits (.Regidx 14)).run m = .ok value m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x14 _ known] <;>
    exact run_read m .x14 _ known

private theorem readR15 (m : Machine) (value : Address) (known : m.regs.get? .x15 = some value) :
    (rX_bits (.Regidx 15)).run m = .ok value m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x15 _ known] <;>
    exact run_read m .x15 _ known

private theorem readPrepared {base : Address} {m t : Machine} {i : Fin 16} {r : Register}
    {value : RegisterType r} (regs : m.regs = (prepared base i t).regs)
    (different : r ≠ .nextPC) (previous : t.regs.get? r = some value) :
    m.regs.get? r = some value := by
  rw [regs, prepared, read_put_other _ _ _ _ different]
  exact previous

private theorem relTarget (base : Address) (i j : Fin 16) (delta : Address)
    (same : BitVec.ofNat 64 (siteAt i).offset + delta = BitVec.ofNat 64 (siteAt j).offset) :
    sitePC base i + delta = sitePC base j := by
  unfold sitePC
  rw [BitVec.add_assoc, same]

private theorem destEven {c : Call} {p : Placement} {s : Machine}
    (b : Boundary c p s) (i : Fin 16) (even : (siteAt i).offset % 2 = 0) :
    Sail.BitVec.access (sitePC c.base i) 0 = 0#1 :=
  aligned_offset c.base b.even _ even

structure Active (c : Call) (p : Placement) (s t : Machine) (i : Fin 16) : Prop where
  stable : Stable p s t
  image : ImageMapped (p.view t) c.base
  pc : t.regs.get? .PC = some (sitePC c.base i)

private theorem Active.write {c : Call} {p : Placement} {s t : Machine} {i j : Fin 16}
    (a : Active c p s t i) (r : Register) (v : RegisterType r) (vol : volatile r = true)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    Active c p s (writeAdvanced c.base i t r v) j :=
  ⟨stable_write a.stable c.base i r v vol, a.image, pc_after i j t r v adjacent⟩

private theorem Active.jump {c : Call} {p : Placement} {s t : Machine} {i j : Fin 16}
    (a : Active c p s t i) :
    Active c p s (jumpAdvanced c.base i t (sitePC c.base j)) j :=
  ⟨stable_branch a.stable c.base i _, a.image, read_put _ _ _⟩

private theorem Active.fall {c : Call} {p : Placement} {s t : Machine} {i j : Fin 16}
    (a : Active c p s t i) (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    Active c p s (fallthrough c.base i t) j :=
  ⟨stable_fallthrough a.stable c.base i, a.image, fallAfter i j t adjacent⟩

private theorem carry {p : Placement} {s t : Machine}
    (stable : Stable p s t) (r : Register) (keep : volatile r = false)
    {v : RegisterType r} (initial : s.regs.get? r = some v) :
    t.regs.get? r = some v := (stable.1.registers r keep).trans initial

private theorem literal {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (i : Fin 16)
    (a : Active c p s t i) (dst : regidx) (r : Register) (vol : .nextPC ≠ r) (imm : BitVec 12)
    (shape : (siteAt i).scalar = .ITYPE (imm, .Regidx 0, dst, .ADDI))
    (v : Address) (bits : sign_extend (m := 64) imm = v) (word : RegisterType r)
    (write : ∀ m : Machine, (wX_bits dst v).run m = .ok () (put m r word)) :
    ClosedSingle c p i t (writeAdvanced c.base i t r word) := by
  apply closedWrite b a.stable a.image i a.pc r word vol
  intro m _
  rw [shape]
  apply execute_addi (value := 0)
  · rfl
  · change (wX_bits dst (0#64 + sign_extend (m := 64) imm)).run m = _
    rw [BitVec.zero_add, bits]
    exact write m

private theorem returned {c : Call} {p : Placement} {s t : Machine} {i : Fin 16}
    (b : Boundary c p s) (a : Active c p s t i)
    (shape : (siteAt i).scalar = .JALR (0, .Regidx 1, .Regidx 0)) :
    ClosedSingle c p i t (jumpAdvanced c.base i t c.stop) := by
  apply closedJump b a.stable a.image i a.pc c.stop
  intro m st regs
  rw [shape]
  have atNext : m.regs.get? .nextPC = some (sequentialTarget c.base i) := by
    rw [regs]
    exact read_put _ _ _
  exact VarintLength.RISCV64.execute_return m _ _
    (carry st .x1 rfl b.initialReturn) atNext b.returnEven ⟨(b.profile m st).1, (b.profile m st).2⟩

private theorem capNat (c : Call) (valid : Valid c.lengths) :
    (768#64 - c.used).toNat = capacity - c.used.toNat := by
  have low : c.used.toNat ≤ 768 := valid.usedWithin
  have high := c.used.isLt
  simp only [capacity, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega


private theorem initialPC {c : Call} {p : Placement} {s : Machine}
    (b : Boundary c p s) : s.regs.get? .PC = some (sitePC c.base 0) := by
  simpa [sitePC, siteAt, sites] using b.initialPC

private theorem usedStep {c : Call} {p : Placement} {s : Machine}
    (b : Boundary c p s) (image : ImageMapped (p.view s) c.base) :
    Segment c p s [eventAt c 0] (writeAdvanced c.base 0 s .x13 c.used) := by
  have step : ClosedSingle c p 0 s (writeAdvanced c.base 0 s .x13 c.used) := by
    apply closedLoad b (Stable.refl p s) image 0 (initialPC b) 152 (.Regidx 10) (.Regidx 13)
      .x13 (by decide) rfl c.connection (c.connection + 152) rfl
      ⟨rfl, Or.inr (Or.inl rfl)⟩ c.used b.usedValue c.used
    · intro m regs
      exact readR10 m _ (readPrepared regs (by decide) b.initialConn)
    · intro m
      rfl
  apply closedEvent step
  change Observation.mk _ _ ((s.regs.get? .x10).map _) = _
  rw [b.initialConn]
  rfl

private theorem requestStep {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (a : Active c p s t 1) (memory : t.mem = s.mem) :
    Segment c p t [eventAt c 1] (writeAdvanced c.base 1 t .x14 c.request) := by
  have input := carry a.stable .x11 rfl b.initialInput
  have data : mappedBytes (p.view t) c.input 8 = c.request := by
    rw [MemStable.view memory]
    exact b.requestValue
  have step : ClosedSingle c p 1 t (writeAdvanced c.base 1 t .x14 c.request) := by
    apply closedLoad b a.stable a.image 1 a.pc 0 (.Regidx 11) (.Regidx 14)
      .x14 (by decide) rfl c.input c.input (BitVec.add_zero _) ⟨rfl, Or.inl rfl⟩ c.request data c.request
    · intro m regs
      exact readR11 m _ (readPrepared regs (by decide) input)
    · intro m
      rfl
  apply closedEvent step
  change Observation.mk _ _ ((t.regs.get? .x11).map _) = _
  rw [input]
  rfl

private theorem execute_sub (s after : Machine) (left right dst : regidx) (x y : BitVec 64)
    (readX : (rX_bits left).run s = .ok x s)
    (readY : (rX_bits right).run s = .ok y s)
    (write : (wX_bits dst (x - y)).run s = .ok () after) :
    (execute_RTYPE right left dst .SUB).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_RTYPE, run_bind, readX, readY, run_pure, RETIRE_SUCCESS, write]

private theorem roomStep {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (a : Active c p s t 3)
    (atUsed : t.regs.get? .x13 = some c.used) (atCap : t.regs.get? .x15 = some (768#64)) :
    Segment c p t [eventAt c 3] (writeAdvanced c.base 3 t .x15 (768#64 - c.used)) := by
  apply closedEvent
  · apply closedWrite b a.stable a.image 3 a.pc .x15 _ (by decide)
    intro m regs
    change (execute_RTYPE (.Regidx 13) (.Regidx 15) (.Regidx 15) .SUB).run m = _
    exact execute_sub _ _ _ _ _ _ _
      (readR15 m _ (readPrepared regs (by decide) atCap))
      (readR13 m _ (readPrepared regs (by decide) atUsed)) rfl
  · rfl

private theorem addStep {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (a : Active c p s t 5)
    (atUsed : t.regs.get? .x13 = some c.used) (atReq : t.regs.get? .x14 = some c.request) :
    Segment c p t [eventAt c 5] (writeAdvanced c.base 5 t .x14 (c.used + c.request)) := by
  apply closedEvent
  · apply closedWrite b a.stable a.image 5 a.pc .x14 _ (by decide)
    intro m regs
    change (execute_RTYPE (.Regidx 13) (.Regidx 14) (.Regidx 14) .ADD).run m = _
    apply ShellSize.RISCV64.execute_add (x := c.request) (y := c.used)
    · exact readR14 m _ (readPrepared regs (by decide) atReq)
    · exact readR13 m _ (readPrepared regs (by decide) atUsed)
    · rw [BitVec.add_comm c.request c.used]
      rfl
  · rfl


private theorem Active.store {c : Call} {p : Placement} {s t : Machine} {i j : Fin 16}
    (b : Boundary c p s) (a : Active c p s t i)
    (address : Address) (grant : Writable c address) (value : Address)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    Active c p s (storedWord c.base (p.physical address) value i t) j := by
  refine ⟨?_, ?_, ?_⟩
  · have pre := a.stable.put .nextPC (sequentialTarget c.base i) rfl
    exact (stable_patch_word b pre address grant value).put .PC (sequentialTarget c.base i) rfl
  · change ImageMapped (p.view (patchWord (prepared c.base i t) (p.physical address) value)) c.base
    exact image_patched_word b a.image address grant value
  · rw [← next_pc _ i j adjacent]
    exact read_put _ _ _

private theorem mappedAfterStore {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (i : Fin 16) {address other : Address}
    (written : Writable c address) (readable : Readable c other 8) (different : address ≠ other)
    (value : Address) :
    mappedBytes (p.view (storedWord c.base (p.physical address) value i t)) other 8 =
      mappedBytes (p.view t) other 8 := by
  change mappedBytes (p.view (VarintLength.RISCV64.patchWord t (p.physical address) value)) other 8 = _
  have general {l r : LinuxMapping} (a : Address) (n : Nat)
      (agree : ∀ i < n, l.byteAt (a + BitVec.ofNat 64 i) = r.byteAt (a + BitVec.ofNat 64 i)) :
      mappedBytes l a n = mappedBytes r a n := by
    induction n using Nat.strongRecOn generalizing a with
    | ind n ih =>
      cases n with
      | zero => rfl
      | succ n =>
        cases n with
        | zero => simpa [mappedBytes] using agree 0 (by decide)
        | succ n =>
          simp only [mappedBytes]
          rw [show l.byteAt a = r.byteAt a by simpa using agree 0 (by omega)]
          rw [ih (n + 1) (by omega) (a + 1#64) (by
            intro i hi
            have h := agree (i + 1) (by omega)
            simpa [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (1#64)] using h)]
  apply general
  intro n inside
  exact congrArg (·.getD 0) (Libp2p.ShellPollSet.RISCV64.patchWord_outside
    t (p.physical address) value (p.physical (atByte other n))
    (b.separateRead address written other readable different n inside))

private theorem usedStore {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (a : Active c p s t 6)
    (conn : t.regs.get? .x10 = some c.connection)
    (sum : t.regs.get? .x14 = some (c.used + c.request)) :
    Segment c p t [eventAt c 6] (storedWord c.base (p.physical (c.connection + 152)) (c.used + c.request) 6 t) := by
  have step : ClosedSingle c p 6 t
      (storedWord c.base (p.physical (c.connection + 152)) (c.used + c.request) 6 t) := by
    apply closedStore b a.stable a.image 6 a.pc (.Regidx 14) (.Regidx 10) 152 rfl
      c.connection (c.connection + 152) rfl (Or.inl rfl) _
    · intro m regs
      exact readR10 m _ (readPrepared regs (by decide) conn)
    · intro m regs
      exact readR14 m _ (readPrepared regs (by decide) sum)
  apply closedEvent step
  change Observation.mk _ _ ((t.regs.get? .x10).map _) = _
  rw [conn]
  rfl

private theorem flagsStep {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (a : Active c p s t 7)
    (conn : t.regs.get? .x10 = some c.connection)
    (data : mappedBytes (p.view t) (c.connection + 8) 8 = c.flags) :
    Segment c p t [eventAt c 7] (writeAdvanced c.base 7 t .x15 c.flags) := by
  have step : ClosedSingle c p 7 t (writeAdvanced c.base 7 t .x15 c.flags) := by
    apply closedLoad b a.stable a.image 7 a.pc 8 (.Regidx 10) (.Regidx 15)
      .x15 (by decide) rfl c.connection (c.connection + 8) rfl
      ⟨rfl, Or.inr (Or.inr rfl)⟩ c.flags data c.flags
    · intro m regs
      exact readR10 m _ (readPrepared regs (by decide) conn)
    · intro m
      rfl
  apply closedEvent step
  change Observation.mk _ _ ((t.regs.get? .x10).map _) = _
  rw [conn]
  rfl

private theorem maskStep {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (a : Active c p s t 8)
    (known : t.regs.get? .x15 = some c.flags) :
    Segment c p t [eventAt c 8] (writeAdvanced c.base 8 t .x15 (c.flags &&& 64)) := by
  apply closedEvent
  · apply closedWrite b a.stable a.image 8 a.pc .x15 _ (by decide)
    intro m regs
    exact ShellSize.RISCV64.execute_andi _ _ (.Regidx 15) (.Regidx 15) 64 _
      (readR15 m _ (readPrepared regs (by decide) known)) rfl
  · rfl

private theorem rawStore {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (a : Active c p s t 10)
    (conn : t.regs.get? .x10 = some c.connection)
    (sum : t.regs.get? .x14 = some (c.used + c.request)) :
    Segment c p t [eventAt c 10] (storedWord c.base (p.physical (c.connection + 1624)) (c.used + c.request) 10 t) := by
  have step : ClosedSingle c p 10 t
      (storedWord c.base (p.physical (c.connection + 1624)) (c.used + c.request) 10 t) := by
    apply closedStore b a.stable a.image 10 a.pc (.Regidx 14) (.Regidx 10) 1624 rfl
      c.connection (c.connection + 1624) rfl (Or.inr (Or.inl rfl)) _
    · intro m regs
      exact readR10 m _ (readPrepared regs (by decide) conn)
    · intro m regs
      exact readR14 m _ (readPrepared regs (by decide) sum)
  apply closedEvent step
  change Observation.mk _ _ ((t.regs.get? .x10).map _) = _
  rw [conn]
  rfl

private theorem outputStore {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (a : Active c p s t 11)
    (saved : t.regs.get? .x13 = some c.used) :
    Segment c p t [eventAt c 11] (storedWord c.base (p.physical c.output) c.used 11 t) := by
  have out := carry a.stable .x12 (by decide) b.initialOutput
  have step : ClosedSingle c p 11 t (storedWord c.base (p.physical c.output) c.used 11 t) := by
    apply closedStore b a.stable a.image 11 a.pc (.Regidx 13) (.Regidx 12) 0 rfl
      c.output c.output (BitVec.add_zero _) (Or.inr (Or.inr rfl)) _
    · intro m regs
      exact readR12 m _ (readPrepared regs (by decide) out)
    · intro m regs
      exact readR13 m _ (readPrepared regs (by decide) saved)
  apply closedEvent step
  change Observation.mk _ _ ((t.regs.get? .x12).map _) = _
  rw [out]
  rfl


private theorem capacityBranch {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (a : Active c p s t 4)
    (room : t.regs.get? .x15 = some (768#64 - c.used)) (req : t.regs.get? .x14 = some c.request) :
    ClosedSingle c p 4 t (if c.request.toNat ≤ capacity - c.used.toNat
      then fallthrough c.base 4 t else jumpAdvanced c.base 4 t (sitePC c.base 14)) := by
  have target := destEven b 14 (by decide)
  have semantics (m : Machine) (st : Stable p s m) (regs : m.regs = (prepared c.base 4 t).regs) :
      (executeScalar (siteAt 4).scalar).run m = .ok (.Retire_Success ())
        (if c.request.toNat ≤ capacity - c.used.toNat then m else put m .nextPC (sitePC c.base 14)) := by
    have effect := ShellSize.RISCV64.execute_bltu m (sitePC c.base 4) (768#64 - c.used) c.request
      (.Regidx 15) (.Regidx 14) 26 (sitePC c.base 14)
      (readPrepared regs (by decide) a.pc)
      (readR15 m _ (readPrepared regs (by decide) room))
      (readR14 m _ (readPrepared regs (by decide) req))
      (relTarget c.base 4 14 _ (by decide +kernel)) target (b.profile m st).1
    rw [capNat c b.valid] at effect
    change (execute_BTYPE 26 (.Regidx 14) (.Regidx 15) .BLTU).run m = _
    by_cases h : c.request.toNat ≤ capacity - c.used.toNat
    · simpa only [h, if_true, show ¬capacity - c.used.toNat < c.request.toNat by omega, if_false] using effect
    · simpa only [h, if_false, show capacity - c.used.toNat < c.request.toNat by omega, if_true] using effect
  by_cases h : c.request.toNat ≤ capacity - c.used.toNat
  · rw [if_pos h]
    apply closedFall b a.stable a.image 4 a.pc
    intro m st regs
    simpa only [h, if_true] using semantics m st regs
  · rw [if_neg h]
    apply closedJump b a.stable a.image 4 a.pc
    intro m st regs
    simpa only [h, if_false] using semantics m st regs

private theorem modeBranch {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (a : Active c p s t 9) (mode : t.regs.get? .x15 = some (c.flags &&& 64)) :
    ClosedSingle c p 9 t (if c.transport then jumpAdvanced c.base 9 t (sitePC c.base 11)
      else fallthrough c.base 9 t) := by
  have semantics (m : Machine) (st : Stable p s m) (regs : m.regs = (prepared c.base 9 t).regs) :
      (executeScalar (siteAt 9).scalar).run m = .ok (.Retire_Success ())
        (if (c.flags &&& 64#64) = 0#64 then m else put m .nextPC (sitePC c.base 11)) :=
    execute_nonzero m (sitePC c.base 9) (c.flags &&& 64) 6 (sitePC c.base 11)
      (readPrepared regs (by decide) a.pc)
      (readR15 m _ (readPrepared regs (by decide) mode))
      (relTarget c.base 9 11 _ (by decide +kernel)) (destEven b 11 (by decide)) (b.profile m st).1
  cases on : c.transport with
  | false =>
    have h : (c.flags &&& 64#64) = 0#64 := by simpa [Call.transport, bne] using on
    apply closedFall b a.stable a.image 9 a.pc
    intro m st regs
    simpa only [h, if_true] using semantics m st regs
  | true =>
    have h : (c.flags &&& 64#64) ≠ 0#64 := by simpa [Call.transport, bne] using on
    apply closedJump b a.stable a.image 9 a.pc
    intro m st regs
    simpa only [h, if_false] using semantics m st regs

private theorem shortReference (c : Call) (valid : Valid c.lengths)
    (short : ¬ c.request.toNat ≤ capacity - c.used.toNat) :
    reserve c.lengths c.transport c.request.toNat = .full :=
  shortage c.lengths c.transport c.request.toNat valid (by
    change capacity - c.used.toNat < c.request.toNat
    omega)

private theorem fitReference (c : Call) (valid : Valid c.lengths)
    (fit : c.request.toNat ≤ capacity - c.used.toNat) :
    reserve c.lengths c.transport c.request.toNat =
      .reserved c.used.toNat
        ⟨c.used.toNat + c.request.toNat, if c.transport then c.raw.toNat else c.used.toNat + c.request.toNat⟩ := by
  have bound : c.used.toNat ≤ capacity := valid.usedWithin
  have sum : c.used.toNat + c.request.toNat ≤ capacity := by omega
  simp [reserve, Call.lengths, sum]


private theorem stable_return {c : Call} {p : Placement} {s t : Machine} {i : Fin 16}
    (a : Active c p s t i) : Stable p s (jumpAdvanced c.base i t c.stop) :=
  stable_branch a.stable c.base i c.stop

private theorem joinClosed {c : Call} {p : Placement} {s t f : Machine} {a b : List Observation}
    (front : Segment c p s a t) (tail : ClosedExecution c.base c.stop (PeerSafe c p) t b f) :
    ClosedExecution c.base c.stop (PeerSafe c p) s (a ++ b) f := by
  induction front with
  | done => exact tail
  | next step _ ih => exact .next step (ih tail)

private theorem storedMemSame (base physical value : Address) (i : Fin 16) (s t : Machine)
    (memory : s.mem = t.mem) :
    (storedWord base physical value i s).mem = (VarintLength.RISCV64.patchWord t physical value).mem := by
  change (VarintLength.RISCV64.patchWord s physical value).mem = _
  exact patchWord_mem_congr _ _ _ _ memory

macro "carryReg" : tactic =>
  `(tactic| first
    | rw [readAdvancedOther _ _ _ _ _ _ (by decide) (by decide) (by decide)]; assumption
    | rw [readJumped _ _ _ _ _ (by decide) (by decide)]; assumption
    | rw [readFall _ _ _ _ (by decide) (by decide)]; assumption
    | rw [readStoredWord _ _ _ _ _ _ (by decide) (by decide)]; assumption
    | exact readAdvancedSame _ _ _ _ _ (by decide))

private theorem successfulReturn {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (a : Active c p s t 11) (saved : t.regs.get? .x13 = some c.used) :
    ∃ final, ClosedExecution c.base c.stop (PeerSafe c p) t
      [eventAt c 11, eventAt c 12, eventAt c 13] final ∧
      Stable p s final ∧ final.regs.get? .x10 = some (0#64) ∧
      final.mem = (VarintLength.RISCV64.patchWord t (p.physical c.output) c.used).mem := by
  let m := storedWord c.base (p.physical c.output) c.used 11 t
  let z := writeAdvanced c.base 12 m .x10 (0#64)
  let final := jumpAdvanced c.base 13 z c.stop
  have am : Active c p s m 12 := a.store b c.output (Or.inr (Or.inr rfl)) c.used (by decide)
  have az : Active c p s z 13 := am.write .x10 0 rfl (by decide)
  have sm := outputStore b a saved
  have sz : Segment c p m [eventAt c 12] z :=
    closedEvent (literal b 12 am (.Regidx 10) .x10 (by decide) 0 rfl 0 rfl 0 (by intro; rfl)) rfl
  have ret : Segment c p z [eventAt c 13] final :=
    closedEvent (returned b az rfl) rfl
  have status : final.regs.get? .x10 = some (0#64) := by
    have h : z.regs.get? .x10 = some (0#64) := by unfold z; carryReg
    unfold final
    carryReg
  exact ⟨final, (sm.trans (sz.trans ret)).close (read_put _ _ _), stable_return az, status, rfl⟩

theorem closed_refinement {c : Call} {p : Placement} {s : Machine}
    (b : Boundary c p s) (image : ImageMapped (p.view s) c.base) :
    ∃ final, ClosedExecution c.base c.stop (PeerSafe c p) s (callTrace c) final ∧
      Stable p s final ∧
      final.regs.get? .x10 = some (if c.request.toNat ≤ capacity - c.used.toNat then (0#64) else (1#64)) ∧
      final.mem = (resultState c p s).mem := by
  let s1 := writeAdvanced c.base 0 s .x13 c.used
  let s2 := writeAdvanced c.base 1 s1 .x14 c.request
  let s3 := writeAdvanced c.base 2 s2 .x15 (768#64)
  let s4 := writeAdvanced c.base 3 s3 .x15 (768#64 - c.used)
  have a0 : Active c p s s 0 := ⟨Stable.refl p s, image, initialPC b⟩
  have a1 : Active c p s s1 1 := a0.write .x13 c.used rfl (by decide)
  have a2 : Active c p s s2 2 := a1.write .x14 c.request rfl (by decide)
  have a3 : Active c p s s3 3 := a2.write .x15 768 rfl (by decide)
  have a4 : Active c p s s4 4 := a3.write .x15 _ rfl (by decide)
  have conn0 := b.initialConn
  have used1 : s1.regs.get? .x13 = some c.used := by unfold s1; carryReg
  have used2 : s2.regs.get? .x13 = some c.used := by unfold s2; carryReg
  have used3 : s3.regs.get? .x13 = some c.used := by unfold s3; carryReg
  have used4 : s4.regs.get? .x13 = some c.used := by unfold s4; carryReg
  have req2 : s2.regs.get? .x14 = some c.request := by unfold s2; carryReg
  have req3 : s3.regs.get? .x14 = some c.request := by unfold s3; carryReg
  have req4 : s4.regs.get? .x14 = some c.request := by unfold s4; carryReg
  have conn1 : s1.regs.get? .x10 = some c.connection := by unfold s1; carryReg
  have conn2 : s2.regs.get? .x10 = some c.connection := by unfold s2; carryReg
  have conn3 : s3.regs.get? .x10 = some c.connection := by unfold s3; carryReg
  have conn4 : s4.regs.get? .x10 = some c.connection := by unfold s4; carryReg

  have cap3 : s3.regs.get? .x15 = some (768#64) := by unfold s3; carryReg
  have room4 : s4.regs.get? .x15 = some (768#64 - c.used) := by unfold s4; carryReg
  have start := (usedStep b image).trans ((requestStep b a1 rfl).trans
    ((closedEvent (literal b 2 a2 (.Regidx 15) .x15 (by decide) 768 rfl 768 rfl 768
        (by intro; rfl)) rfl).trans (roomStep b a3 used3 cap3)))
  have branch := capacityBranch b a4 room4 req4
  by_cases fit : c.request.toNat ≤ capacity - c.used.toNat
  · rw [if_pos fit] at branch
    let s5 := fallthrough c.base 4 s4
    let s6 := writeAdvanced c.base 5 s5 .x14 (c.used + c.request)
    let s7 := storedWord c.base (p.physical (c.connection + 152)) (c.used + c.request) 6 s6
    let s8 := writeAdvanced c.base 7 s7 .x15 c.flags
    let s9 := writeAdvanced c.base 8 s8 .x15 (c.flags &&& 64)
    have a5 : Active c p s s5 5 := a4.fall (by decide)
    have a6 : Active c p s s6 6 := a5.write .x14 _ rfl (by decide)
    have a7 : Active c p s s7 7 := a6.store b (c.connection + 152) (Or.inl rfl) _ (by decide)
    have a8 : Active c p s s8 8 := a7.write .x15 _ rfl (by decide)
    have a9 : Active c p s s9 9 := a8.write .x15 _ rfl (by decide)
    have used5 : s5.regs.get? .x13 = some c.used := by unfold s5; carryReg
    have used6 : s6.regs.get? .x13 = some c.used := by unfold s6; carryReg
    have used7 : s7.regs.get? .x13 = some c.used := by unfold s7; carryReg
    have used8 : s8.regs.get? .x13 = some c.used := by unfold s8; carryReg
    have used9 : s9.regs.get? .x13 = some c.used := by unfold s9; carryReg
    have req5 : s5.regs.get? .x14 = some c.request := by unfold s5; carryReg
    have sum6 : s6.regs.get? .x14 = some (c.used + c.request) := by unfold s6; carryReg
    have sum7 : s7.regs.get? .x14 = some (c.used + c.request) := by unfold s7; carryReg
    have sum8 : s8.regs.get? .x14 = some (c.used + c.request) := by unfold s8; carryReg
    have sum9 : s9.regs.get? .x14 = some (c.used + c.request) := by unfold s9; carryReg
    have conn5 : s5.regs.get? .x10 = some c.connection := by unfold s5; carryReg
    have conn6 : s6.regs.get? .x10 = some c.connection := by unfold s6; carryReg
    have conn7 : s7.regs.get? .x10 = some c.connection := by unfold s7; carryReg
    have conn8 : s8.regs.get? .x10 = some c.connection := by unfold s8; carryReg
    have conn9 : s9.regs.get? .x10 = some c.connection := by unfold s9; carryReg

    have word8 : s8.regs.get? .x15 = some c.flags := by unfold s8; carryReg
    have masked9 : s9.regs.get? .x15 = some (c.flags &&& 64) := by unfold s9; carryReg
    have flags7 : mappedBytes (p.view s7) (c.connection + 8) 8 = c.flags := by
      have different : c.connection + 152 ≠ c.connection + 8 := by bv_omega
      exact (mappedAfterStore b 6 (Or.inl rfl) ⟨rfl, Or.inr (Or.inr rfl)⟩ different _).trans b.flagsValue
    have head := start.trans ((closedEvent branch rfl).trans ((addStep b a5 used5 req5).trans
      ((usedStore b a6 conn6 sum6).trans ((flagsStep b a7 conn7 flags7).trans (maskStep b a8 word8)))))
    have mode := modeBranch b a9 masked9
    let usedRef := VarintLength.RISCV64.patchWord s (p.physical (c.connection + 152)) (c.used + c.request)
    have usedMem : s9.mem = usedRef.mem := storedMemSame _ _ _ _ s6 s rfl
    cases trans : c.transport with
    | false =>
      rw [trans] at mode
      let s10 := fallthrough c.base 9 s9
      let s11 := storedWord c.base (p.physical (c.connection + 1624)) (c.used + c.request) 10 s10
      have a10 : Active c p s s10 10 := a9.fall (by decide)
      have a11 : Active c p s s11 11 := a10.store b (c.connection + 1624) (Or.inr (Or.inl rfl)) _ (by decide)
      have used10 : s10.regs.get? .x13 = some c.used := by unfold s10; carryReg
      have used11 : s11.regs.get? .x13 = some c.used := by unfold s11; carryReg
      have conn10 : s10.regs.get? .x10 = some c.connection := by unfold s10; carryReg
      have sum10 : s10.regs.get? .x14 = some (c.used + c.request) := by unfold s10; carryReg
      obtain ⟨final, tail, st, status, mem⟩ := successfulReturn b a11 used11
      have sequence := joinClosed (head.trans ((closedEvent mode rfl).trans (rawStore b a10 conn10 sum10))) tail
      refine ⟨final, ?_, st, by simpa only [fit, if_true] using status, ?_⟩
      · simpa only [callTrace, callSites, fit, if_true, trans, Bool.false_eq_true, if_false] using sequence
      · have folded := storedMemSame c.base (p.physical (c.connection + 1624)) (c.used + c.request) 10 s10 usedRef usedMem
        rw [mem, patchWord_mem_congr s11 _ _ _ folded, resultState, fitReference c b.valid fit]
        simp [trans, BitVec.ofNat_add, usedRef]
    | true =>
      rw [trans] at mode
      let s11 := jumpAdvanced c.base 9 s9 (sitePC c.base 11)
      have a11 : Active c p s s11 11 := a9.jump
      have used11 : s11.regs.get? .x13 = some c.used := by unfold s11; carryReg
      obtain ⟨final, tail, st, status, mem⟩ := successfulReturn b a11 used11
      have sequence := joinClosed (head.trans (closedEvent mode rfl)) tail
      refine ⟨final, ?_, st, by simpa only [fit, if_true] using status, ?_⟩
      · simpa only [callTrace, callSites, fit, if_true, trans] using sequence
      · rw [mem, patchWord_mem_congr s11 _ _ _ (show s11.mem = usedRef.mem from usedMem),
          resultState, fitReference c b.valid fit]
        simp [trans, BitVec.ofNat_add, usedRef]
  · rw [if_neg fit] at branch
    let s14 := jumpAdvanced c.base 4 s4 (sitePC c.base 14)
    let s15 := writeAdvanced c.base 14 s14 .x10 (1#64)
    let final := jumpAdvanced c.base 15 s15 c.stop
    have a14 : Active c p s s14 14 := a4.jump
    have a15 : Active c p s s15 15 := a14.write .x10 1 rfl (by decide)
    have status15 : s15.regs.get? .x10 = some (1#64) := by unfold s15; carryReg
    have status : final.regs.get? .x10 = some (1#64) := by unfold final; carryReg
    have s14Step := closedEvent (literal b 14 a14 (.Regidx 10) .x10 (by decide) 1 rfl 1 rfl 1 (by intro; rfl)) rfl
    have s15Step : Segment c p s15 [eventAt c 15] final := closedEvent (returned b a15 rfl) rfl
    have run := (start.trans ((closedEvent branch rfl).trans (s14Step.trans s15Step))).close (read_put _ _ _)
    refine ⟨final, ?_, stable_return a15, by simpa only [fit, if_false] using status, ?_⟩
    · simpa only [callTrace, callSites, fit, if_false] using run
    · rw [resultState, shortReference c b.valid fit]
      rfl

end Libp2p.NoiseOut.RISCV64
