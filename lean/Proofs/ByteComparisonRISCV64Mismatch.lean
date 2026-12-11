import Proofs.ByteComparisonRISCV64Guard

namespace Libp2p.ByteComparison.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.Copy.RISCV64 (GPR)
open Libp2p.VarintPut.RISCV64 (OrdinaryWordWrite patchWord)

theorem Path.append {base : Address} {is js : List Index} {s t u : Machine}
    (one : Path base is s t) (two : Path base js t u) : Path base (is ++ js) s u := by
  induction one with
  | done => exact two
  | step one _ ih => exact .step one (ih two)

structure ExitShape (status : Address) (start jump : Index) (disp : BitVec 21) : Prop where
  statusWrite : Immediate start (.Regidx 0) (.Regidx 10) (· + status)
  transfer : Jump jump disp
  sequential : ∀ base, sequentialTarget base start = sitePC base jump

theorem successShape : ExitShape 0 16 17 10 := by
  refine ⟨.success, .success, ?_⟩
  intro base
  change base + 60#64 + 2#64 = base + 62#64
  rw [BitVec.add_assoc]
  rfl

theorem rejectShape : ExitShape 1 18 19 6 := by
  refine ⟨.reject, .rejected, ?_⟩
  intro base
  change base + 64#64 + 2#64 = base + 66#64
  rw [BitVec.add_assoc]
  rfl

set_option maxRecDepth 4000
theorem statusExit {p : Placement} {base status : Address} {start jump : Index} {disp : BitVec 21}
    {s t : Machine} {writes : List Region}
    (boundary : Boundary p s base writes) (frame : Frame p writes s t)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : t.regs.get? .PC = some (sitePC base start))
    (shape : ExitShape status start jump disp) :
    ∃ u, Path base [start, jump] t u ∧ Frame p writes s u ∧
      u.regs.get? .PC = some (sitePC base 21) ∧ u.regs.get? .x10 = some status ∧
      u.mem = t.mem ∧ u.regs.get? .x2 = t.regs.get? .x2 := by
  let a := linearState base start t .descriptor status
  let u := redirect base jump (sitePC base 21) a
  have code := frame.codeAt boundary valid loaded even pc
  have zero : (rX_bits (.Regidx 0)).run (staged base start t) = .ok 0 (staged base start t) := rfl
  have first := code.immediate shape.statusWrite zero (GPR.descriptor.write _ (0 + status))
    ((GPR.descriptor.setNextPC _ _).trans (read_put _ _ _))
  have one : Fetched base start t a := by
    change Fetched base start t (linearState base start t .descriptor (0#64 + status)) at first
    rw [BitVec.zero_add] at first
    exact first
  have frameA : Frame p writes s a :=
    (((frame.stage base start).trans (Frame.putLocal p writes _ .x10 rfl _)).trans
      (Frame.putLocal p writes _ .PC rfl _))
  have pcA : a.regs.get? .PC = some (sitePC base jump) :=
    (linearPC _ _ _ _ _).trans (congrArg some (shape.sequential base))
  obtain ⟨compressed, _⟩ := boundary.profile _ (frameA.stage base jump).stable
  have retire := retireJump shape.transfer pcA (sitePC_even even 21) compressed
  have jumpCode := frameA.codeAt boundary valid loaded even pcA
  have two : Fetched base jump a u :=
    ⟨pcA, fetch_site jumpCode.image even jumpCode.compressed (siteMember jump)
      pcA jumpCode.word jumpCode.lower jumpCode.higher,
      decoded_with_extensions a jumpCode.compressed jumpCode.landing (siteMember jump), retire⟩
  have same (r : Register) (outPC : r ≠ .PC) (outNext : r ≠ .nextPC) :
      u.regs.get? r = a.regs.get? r :=
    (read_put_other _ .PC r _ outPC).trans
      ((read_put_other _ .nextPC r _ outNext).trans (read_put_other _ .nextPC r _ outNext))
  have statusA : a.regs.get? .x10 = some status := linearGet base start t .descriptor status
  have stackA : a.regs.get? .x2 = t.regs.get? .x2 :=
    (read_put_other _ .PC .x2 _ (by decide)).trans
      ((read_put_other _ .x10 .x2 _ (by decide)).trans (read_put_other _ .nextPC .x2 _ (by decide)))
  exact ⟨u, .step one (.step two (.done u)), frameA.redirect _ _ _, read_put _ _ _,
    (same .x10 (by decide) (by decide)).trans statusA, rfl,
    (same .x2 (by decide) (by decide)).trans stackA⟩

structure MismatchOutput (p : Placement) (initial : Machine) (out : Address)
    (writes : List Region) : Prop where
  allowed : (⟨out, 8⟩ : Region) ∈ writes
  grant : ∀ t, Stable p initial t → OrdinaryWordWrite t out (p.physical out)
  aligned : out.toNat % 8 = 0
  span : Span ⟨out, 8⟩ out 8
  contiguous : ∀ i < 8, p.physical (out + BitVec.ofNat 64 i) = p.physical out + BitVec.ofNat 64 i
  ordinary : ∀ a, (⟨out, 8⟩ : Region).Contains a → p.ordinary (p.physical a)

theorem outputZero {p : Placement} {base out : Address} {s t : Machine} {writes : List Region}
    (boundary : Boundary p s base writes) (frame : Frame p writes s t)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : t.regs.get? .PC = some (sitePC base 15))
    (output : MismatchOutput p s out writes) (ptr : t.regs.get? .x13 = some out) :
    let u := put (patchWord (staged base 15 t) (p.physical out) 0) .PC (sequentialTarget base 15)
    Fetched base 15 t u ∧ Frame p writes s u ∧ u.regs.get? .PC = some (sitePC base 16) ∧
      u.mem = (patchWord t (p.physical out) 0).mem ∧ u.regs.get? .x2 = t.regs.get? .x2 := by
  intro u
  let a := staged base 15 t
  have pointer : a.regs.get? .x13 = some out :=
    (read_put_other t .nextPC .x13 _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 13)).run a = .ok out a := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read a .x13 out pointer]
  have zero : (rX_bits (.Regidx 0)).run a = .ok 0 a := rfl
  have effective : out + sign_extend (m := 64) (0 : BitVec 12) = out := BitVec.add_zero _
  have stagedFrame := frame.stage base 15
  have stored := storeFetched (frame.codeAt boundary valid loaded even pc) StoreSite.mismatch rd zero
    effective (output.grant _ stagedFrame.stable) output.aligned
  have written := stagedFrame.patchWord output.allowed output.contiguous output.ordinary 0 output.span
  have advance : sequentialTarget base 15 = sitePC base 16 := by
    change base + 56#64 + 4#64 = base + 60#64
    rw [BitVec.add_assoc]
    rfl
  have mem : u.mem = (patchWord t (p.physical out) 0).mem :=
    Libp2p.VarintPut.RISCV64.patchWord_mem_congr a t _ _ rfl
  have sp : u.regs.get? .x2 = t.regs.get? .x2 := by
    change (put (patchWord a (p.physical out) 0) .PC _).regs.get? .x2 = _
    rw [read_put_other _ _ _ _ (by decide), Libp2p.VarintPut.RISCV64.patchWord_regs]
    exact read_put_other _ _ _ _ (by decide)
  exact ⟨stored, written.trans (Frame.putLocal p writes _ .PC rfl _),
    (read_put _ _ _).trans (congrArg some advance), mem, sp⟩

end Libp2p.ByteComparison.RISCV64
