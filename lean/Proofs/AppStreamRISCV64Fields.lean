import Proofs.AppStreamRISCV64Scalar

noncomputable section

namespace Libp2p.AppStream.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine executeScalar)
open MplexHeader.RISCV64 (Outside physicalApart)
open ConnHandle.RISCV64 (read_x1 read_x2 read_x5 write_x1 write_x5)
open VarintLength.RISCV64 (applyPeerWrites applyPeerWrites_regs put_peers region_contains_offset)

variable [placement : Placement] [inner : Stream.RISCV64.Placement]
variable {c : Call} {p : Mapping} {s t u : Machine} {i j : Fin 23}

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

open VarintLength.RISCV64 (address_offset)

structure Saved (c : Call) (p : Mapping) (s t : Machine) : Prop where
  output : t.regs.get? .x6 = some c.output
  returnPC : mappedBytes (p.view t) (c.slot 24) 8 = c.caller
  outside : Outside p s t [c.wholeFrame, c.out]

omit placement inner in
theorem Saved.move (q : Saved c p s t) (mem : u.mem = t.mem)
    (out : u.regs.get? .x6 = t.regs.get? .x6) : Saved c p s u := by
  have maps : p.view u = p.view t := by simp only [Discv5.RISCV64.LinuxRAM.Placement.view, mem]
  exact ⟨out.trans q.output, by rw [maps]; exact q.returnPC,
    fun a h => by rw [mem]; exact q.outside a h⟩

theorem Saved.branch (q : Saved c p s t) (f : Flow c p s t u i j) : Saved c p s u :=
  q.move f.mem (f.regs _ (by decide) (by decide))

theorem Saved.advance (q : Saved c p s t) (n : Fin 23) (reg : Register) (v : RegisterType reg)
    (other : .x6 ≠ reg) : Saved c p s (advanceRegister c.base n t reg v) :=
  q.move rfl (advance_other _ _ _ _ _ _ (by decide) (by decide) other)

theorem widened (b : Boundary c p s) (call : Invocation c p s t)
    (frame : Outside p t u [c.streamCall.frame, c.streamCall.out]) :
    Outside p s u [c.wholeFrame, c.out] := by
  apply call.outside.trans
  intro a h
  apply frame a
  intro reg hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rintro ⟨v, hit, same⟩
  apply h c.wholeFrame List.mem_cons_self
  refine ⟨v, ?_, same⟩
  rcases hr with rfl | rfl
  · exact nestedFrameContains hit
  · exact resultContains b hit

omit placement inner in
theorem fieldBounds (valid : Stream.Valid c.extent c.geometry)
    (present : c.live p s ≠ 0) (f : Nat) (limit : f + 8 ≤ Stream.stride) (align : f % 8 = 0) :
    c.live p s + f + 8 ≤ c.extent ∧ (c.live p s + f) % 8 = 0 := by
  obtain ⟨al, fit⟩ := liveOffset_geometry valid (c.wordAt p s) (c.handle p s) present
  change c.live p s + Stream.stride ≤ c.extent at fit
  change c.live p s % 8 = 0 at al
  exact ⟨by omega, by rw [Nat.add_mod, al, align]⟩

theorem fieldLoad (b : Boundary c p s) (a : Active c p s t i) (q : Saved c p s t)
    (present : c.live p s ≠ 0) (f : Nat) (limit : f + 8 ≤ Stream.stride) (align : f % 8 = 0)
    (imm : BitVec 12) (ext : imm.signExtend 64 = BitVec.ofNat 64 f)
    (shape : (siteAt i).scalar = .LOAD (imm, r 5, r 28, false, 8))
    (ptr : t.regs.get? .x5 = some (c.node + BitVec.ofNat 64 (c.live p s)))
    (obs : observed c.base i t = wrapperEvent c (c.live p s) i)
    (next : sequential 0 i = sitePC 0 j) :
    let u := advanceRegister c.base i t .x28 (c.wordAt p s (c.live p s + f))
    ClosedStep c p (c.live p s) i t u ∧ Active c p s u j := by
  obtain ⟨fits, aligned⟩ := fieldBounds b.geometry present f limit align
  let off := c.live p s + f
  let addr := c.node + BitVec.ofNat 64 off
  have loan : Span c.state addr 8 := by
    intro k hk
    unfold addr
    rw [address_offset]
    exact region_contains_offset _ b.stateValid _ (by change off + k < c.extent; unfold off; omega)
  have read : mappedBytes (p.view t) addr 8 = c.wordAt p s off := by
    apply q.outside.word_agree
    intro k hk reg hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rintro ⟨v, hit, same⟩
    rcases hr with rfl | rfl
    · exact b.frameState v hit _ (loan k hk) same
    · exact b.outputState v hit _ (loan k hk) same
  exact a.load b (r 5) (r 28) .x28 id imm (c.node + BitVec.ofNat 64 (c.live p s))
    addr (c.wordAt p s off) shape (fun m eq => read_x5 m _ (by rw [eq, prepare_read (by decide)]; exact ptr))
    (.inr (.inr ⟨off, fits, aligned, rfl⟩)) (by rw [ext, address_offset])
    (aligned_offset _ _ b.stateAligned aligned) read ⟨c.state, by simp [Call.loans], loan⟩
    (fun _ _ => rfl) (by decide) (by decide) rfl obs next

theorem op11 (b : Boundary c p s) (a : Active c p s t 11) (q : Saved c p s t)
    (present : c.live p s ≠ 0) (ptr : t.regs.get? .x5 = some (c.node + BitVec.ofNat 64 (c.live p s))) :
    let u := advanceRegister c.base 11 t .x28 (c.wordAt p s (c.live p s + kindField))
    ClosedStep c p (c.live p s) 11 t u ∧ Active c p s u 12 := by
  apply fieldLoad b a q present kindField (by decide) (by decide) 32 rfl rfl ptr _ rfl
  simp only [observed, wrapperEvent, ptr, Option.map_some, BitVec.ofNat_add, BitVec.add_assoc]
  rfl

theorem op14 (b : Boundary c p s) (a : Active c p s t 14) (q : Saved c p s t)
    (present : c.live p s ≠ 0) (ptr : t.regs.get? .x5 = some (c.node + BitVec.ofNat 64 (c.live p s))) :
    let u := advanceRegister c.base 14 t .x28 (c.wordAt p s (c.live p s + flagsField))
    ClosedStep c p (c.live p s) 14 t u ∧ Active c p s u 15 := by
  apply fieldLoad b a q present flagsField (by decide) (by decide) 24 rfl rfl ptr _ rfl
  simp only [observed, wrapperEvent, ptr, Option.map_some, BitVec.ofNat_add, BitVec.add_assoc]
  rfl


end Libp2p.AppStream.RISCV64
