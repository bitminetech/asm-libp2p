import Proofs.MplexHeaderRISCV64Execution
import Proofs.VarintPutRISCV64Concurrency

namespace Libp2p.MplexHeader.RISCV64

open LeanRV64D LeanRV64D.Functions Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (Machine region_contains_offset)
open Libp2p.VarintPut.RISCV64 (applyPeerWrites applyPeerWrites_regs
  view_patch_peer mappedBytes_peers patchWord_commute_peers)

abbrev Peer := Address × BitVec 8

/-- A peer write changes ordinary physical RAM outside all borrowed regions. -/
def PeerSafe (p : Placement) (base input out sp peer : Address) : Prop :=
  p.ordinary peer ∧ ∀ r ∈ [wrapperRegion base, writerRegion base, inputRegion input,
    outputRegion out, stackRegion sp], ∀ a, r.Contains a → p.physical a ≠ peer

def SafeWrites (p : Placement) (base input out sp : Address) (writes : List Peer) : Prop :=
  ∀ w ∈ writes, PeerSafe p base input out sp w.1

theorem SafeWrites.stable {p : Placement} {s t : Machine} {base input out sp : Address}
    {writes : List Peer} (safe : SafeWrites p base input out sp writes) (stable : Stable p s t) :
    Stable p s (applyPeerWrites t writes) :=
  stable.trans (Stable.fromWriter
    (VarintPut.RISCV64.stable_peers p t writes (fun w h => (safe w h).1)))

theorem SafeWrites.span {p : Placement} {base input out sp : Address} {writes : List Peer}
    (safe : SafeWrites p base input out sp writes) {r : Region}
    (loan : r ∈ [wrapperRegion base, writerRegion base, inputRegion input, outputRegion out, stackRegion sp])
    {a : Address} {n : Nat} (span : Span r a n) :
    ∀ w ∈ writes, ∀ i < n, p.physical (a + BitVec.ofNat 64 i) ≠ w.1 :=
  fun w h i hi => (safe w h).2 r loan _ (span i hi)

theorem SafeWrites.image {p : Placement} {base input out sp : Address} {writes : List Peer}
    (safe : SafeWrites p base input out sp writes) {s : Machine}
    (valid : (wrapperRegion base).Valid) (loaded : ImageMapped (p.view s) base) :
    ImageMapped (p.view (applyPeerWrites s writes)) base := by
  intro i hi
  have apart : ∀ w ∈ writes, p.physical (base + BitVec.ofNat 64 i) ≠ w.1 :=
    fun w h => (safe w h).2 (wrapperRegion base) (by simp) _
      (region_contains_offset (wrapperRegion base) valid i
        (show i < executableExtent from Nat.lt_trans hi (by decide)))
  have unchanged : (p.view (applyPeerWrites s writes)).byteAt (base + BitVec.ofNat 64 i) =
      (p.view s).byteAt (base + BitVec.ofNat 64 i) := by
    clear loaded safe
    induction writes generalizing s with
    | nil => rfl
    | cons w rest ih =>
      change (p.view (applyPeerWrites (VarintPut.RISCV64.patchByte s w.1 w.2) rest)).byteAt _ = _
      rw [ih (fun v h => apart v (by simp [h])),
        view_patch_peer p s w.1 (base + BitVec.ofNat 64 i) w.2 (apart w (by simp))]
  exact unchanged.trans (loaded i hi)

theorem put_peers (s : Machine) (r : Register) (v : RegisterType r) (writes : List Peer) :
    put (applyPeerWrites s writes) r v = applyPeerWrites (put s r v) writes :=
  VarintPut.RISCV64.put_peers s r v writes

theorem prepare_peers (base : Address) (i : Fin 13) (s : Machine) (writes : List Peer) :
    prepare base i (applyPeerWrites s writes) = applyPeerWrites (prepare base i s) writes := by
  simp only [prepare, put_peers]

theorem advanceReg_peers (base : Address) (i : Fin 13) (s : Machine) (r : Register)
    (v : RegisterType r) (writes : List Peer) :
    advanceReg base i (applyPeerWrites s writes) r v =
      applyPeerWrites (advanceReg base i s r v) writes := by
  simp only [advanceReg, prepare_peers, put_peers]

theorem branchToWriter_peers (base : Address) (i : Fin 13) (s : Machine) (writes : List Peer) :
    branchToWriter base i (applyPeerWrites s writes) =
      applyPeerWrites (branchToWriter base i s) writes := by
  simp only [branchToWriter, prepare_peers, put_peers]

theorem Saved.peers {p : Placement} {s : Machine} {base input out sp link : Address}
    {writes : List Peer} (safe : SafeWrites p base input out sp writes)
    (valid : (stackRegion sp).Valid) (saved : Saved p s input out sp link) :
    Saved p (applyPeerWrites s writes) input out sp link := by
  have unchanged {a : Address} (loan : Span (stackRegion sp) a 8) :
      mappedBytes (p.view (applyPeerWrites s writes)) a 8 = mappedBytes (p.view s) a 8 :=
    mappedBytes_peers p s a 8 writes (safe.span (by simp) loan)
  have first : Span (stackRegion sp) (privateStack sp) 8 := by
    simpa only [BitVec.add_zero] using stack_word valid (offset := 0) (by decide)
  exact ⟨(unchanged first).trans saved.inputWord,
    (unchanged (stack_word valid (offset := 8) (by decide))).trans saved.outputWord,
    (unchanged (stack_word valid (offset := 24) (by decide))).trans saved.linkWord⟩

theorem saveWord_peers {p : Placement} {s t : Machine} {base input out sp link addr : Address}
    (entry : Entry p s base input out sp link) (i : Fin 13) (value : Address)
    (loan : Span (stackRegion sp) addr 8) {writes : List Peer}
    (safe : SafeWrites p base input out sp writes) :
    saveWord p base i (applyPeerWrites t writes) addr value =
      applyPeerWrites (saveWord p base i t addr value) writes := by
  have apart (w : Peer) (h : w ∈ writes) (j : Nat) (hj : j < 8) :
      w.1 ≠ p.physical addr + BitVec.ofNat 64 j := by
    rw [← entry.boundary.contiguous addr (.inl loan) j hj]
    exact (safe.span (by simp) loan w h j hj).symm
  simp only [saveWord, prepare_peers, patchWord_commute_peers _ _ _ _ apart, put_peers]

/-- The wrapper can fetch and retire a step after all earlier external writes. -/
def ClosedStep (p : Placement) (base input out sp : Address) (i : Fin 13)
    (s t : Machine) : Prop :=
  ∀ writes, SafeWrites p base input out sp writes →
    fetchedStep base i (applyPeerWrites s writes) (applyPeerWrites t writes)

theorem Entry.ready_peers {p : Placement} {s t : Machine} {base input out sp link : Address}
    (entry : Entry p s base input out sp link) (stable : Stable p s t)
    (loaded : ImageMapped (p.view t) base) (i : Fin 13)
    (pc : t.regs.get? .PC = some (sitePC base i)) {writes : List Peer}
    (safe : SafeWrites p base input out sp writes) :
    FetchContext (p.view (applyPeerWrites t writes)) (applyPeerWrites t writes) base i :=
  entry.ready (safe.stable stable) (safe.image entry.codeValid loaded) i
    (by rw [applyPeerWrites_regs]; exact pc)

theorem Entry.store_closed {p : Placement} {s t : Machine} {base input out sp link addr : Address}
    (e : Entry p s base input out sp link) (prior : CallStage p s t base input out sp)
    (i : Fin 13) (pc : t.regs.get? .PC = some (sitePC base i))
    (src : regidx) (imm : BitVec 12) (value : Address)
    (instruction : (siteAt i).scalar = .STORE (imm, src, .Regidx 2, 8))
    (known : ∀ u, u.regs = t.regs → (rX_bits src).run (prepare base i u) = .ok value (prepare base i u))
    (loan : Span (stackRegion sp) addr 8) (aligned : addr.toNat % 8 = 0)
    (effective : privateStack sp + imm.signExtend 64 = addr) :
    ClosedStep p base input out sp i t (saveWord p base i t addr value) := by
  intro writes safe
  rw [← saveWord_peers e i value loan safe]
  have stack : (applyPeerWrites t writes).regs.get? .x2 = some (privateStack sp) :=
    by rw [applyPeerWrites_regs]; exact prior.stack
  exact (e.boundary.stackStore (safe.stable prior.stable)
    (e.ready_peers prior.stable prior.image i pc safe) src imm value instruction
    (known _ (applyPeerWrites_regs _ _)) stack aligned loan effective).1

theorem Entry.load_closed {p : Placement} {s t : Machine} {base input out sp link addr : Address}
    (e : Entry p s base input out sp link) (stable : Stable p s t)
    (image : ImageMapped (p.view t) base) (i : Fin 13) (pc : t.regs.get? .PC = some (sitePC base i))
    (dst : regidx) (reg : Register) (value : BitVec 64 → RegisterType reg) (imm : BitVec 12)
    (instruction : (siteAt i).scalar = .LOAD (imm, .Regidx 2, dst, false, 8))
    (permitted : mutable reg = true) (notNext : .nextPC ≠ reg)
    (write : ∀ u word, (wX_bits dst word).run (prepare base i u) =
      .ok () (put (prepare base i u) reg (value word)))
    (stack : t.regs.get? .x2 = some (privateStack sp))
    (loan : Span (stackRegion sp) addr 8) (aligned : addr.toNat % 8 = 0)
    (effective : privateStack sp + imm.signExtend 64 = addr) :
    ClosedStep p base input out sp i t (advanceReg base i t reg (value (mappedBytes (p.view t) addr 8))) := by
  intro writes safe
  have readEq := mappedBytes_peers p t addr 8 writes (safe.span (by simp) loan)
  have moved := (e.boundary.stackLoad (safe.stable stable)
    (e.ready_peers stable image i pc safe) dst reg value imm instruction permitted notNext
    (write _) (by rw [applyPeerWrites_regs]; exact stack) aligned loan effective).1
  rw [readEq] at moved
  rw [← advanceReg_peers]
  exact moved

end Libp2p.MplexHeader.RISCV64
