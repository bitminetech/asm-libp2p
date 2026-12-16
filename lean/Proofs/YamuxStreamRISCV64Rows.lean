import Proofs.StreamNewRISCV64Equal
import Proofs.MuxRstRISCV64Equal
import Proofs.YamuxStreamRISCV64Lookup
noncomputable section
namespace Libp2p.YamuxStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


open SeenFind (AtByte)

theorem rowAligned (v : Valid q) (nz : StreamNew.slot q.stream ≠ 0) : (StreamNew.slot q.stream).toNat % 8 = 0 := by
  rw [(StreamNew.record v.stream nz).2]
  have := v.stream.table.2.1
  omega

theorem rowFit (v : Valid q) (nz : StreamNew.slot q.stream ≠ 0) {i : Nat} (lim : i+8 ≤ 368) :
    (StreamNew.slot q.stream).toNat + i + 8 ≤ q.stream.extent := by
  have := (StreamNew.range v.stream nz).2
  omega

theorem rowAddress (c : Call) (i : Nat) :
    c.row+word i = c.state+word ((StreamNew.slot c.q.stream).toNat + i) := by
  simp [Call.row,word,BitVec.ofNat_add,BitVec.add_assoc]

theorem rowPart (e : Boundary c p s) (nz : StreamNew.slot c.q.stream ≠ 0) (i : Nat) (lim : i+8 ≤ 368)
    {a : Word} (h : AtByte (c.row+word i) 8 a) : c.stateMem.Contains a := by
  rw [rowAddress] at h
  exact statePart e (rowFit e.valid nz lim) h

theorem rowW (e : Boundary c p s) (nz : StreamNew.slot c.q.stream ≠ 0) (i : Nat)
    (ha : i%8 = 0) (hi : i+8 ≤ 368) : c.writable (c.row+word i) := by
  rw [rowAddress]
  have := rowAligned e.valid nz
  exact stateW e _ (by omega) (rowFit e.valid nz hi)

theorem rowRest (e : Boundary c p s) (h : Delta p c.rest (spills c p s) t)
    (nz : StreamNew.slot c.q.stream ≠ 0) (i : Nat) (ha : i%8 = 0) (hi : i+8 ≤ 368) (x : Word) :
    Delta p c.rest (spills c p s) (storeWord p t (c.row+word i) x) :=
  Delta.set e h (rowW e nz i ha hi) (fun _ a => .inr (.inl (rowPart e nz i hi a))) x


theorem ownerChange (e : Boundary c p s) (h : Delta p c.rest (spills c p s) t)
    (j : Nat) (ha : j%8 = 0) (hi : j+8 ≤ 1680) (v : Word) :
    Delta p c.rest (spills c p s) (storeWord p t (c.state+conn c.q+word j) v) :=
  Delta.set e h (connW e j ha hi) (fun _ a => .inr (.inl (ownerPart e j hi a))) v

theorem beforeAck (e : Boundary c p s) (nz : StreamNew.slot c.q.stream ≠ 0)
    (j : Nat) (hj : j+8 ≤ 80) :
    loadWord p (storeWord p t (c.row+24) 4) (c.frame+word j) = loadWord p t (c.frame+word j) := by
  apply preserved e (rowW e nz 24 (by decide) (by decide)) (fun _ a => .inl (framePart e hj a))
  exact fun _ a g => e.reserved _ (framePart e hj a) (.inl (rowPart e nz 24 (by decide) g))

end Libp2p.YamuxStream.RISCV64
