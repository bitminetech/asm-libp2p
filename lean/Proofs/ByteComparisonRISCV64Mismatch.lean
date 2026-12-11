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
  cleanStart : start ∈ cleanSites
  cleanJump : jump ∈ cleanSites

theorem successShape : ExitShape 0 16 17 10 := by
  refine ⟨.success, .success, ?_, by decide, by decide⟩
  intro base
  change base + 60#64 + 2#64 = base + 62#64
  rw [BitVec.add_assoc]
  rfl

theorem rejectShape : ExitShape 1 18 19 6 := by
  refine ⟨.reject, .rejected, ?_, by decide, by decide⟩
  intro base
  change base + 64#64 + 2#64 = base + 66#64
  rw [BitVec.add_assoc]
  rfl

set_option maxRecDepth 4000
theorem statusExit {p : Placement} {base status job sp out : Address} {start jump : Index} {disp : BitVec 21}
    {s t : Machine} {writes regions : List Region}
    (boundary : Boundary p s base writes) (frame : Frame p writes s t)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : t.regs.get? .PC = some (sitePC base start))
    (shape : ExitShape status start jump disp) :
    ∃ u, LocalPath p base regions [start, jump] ([start, jump].map (publicEvent base job sp out)) t u ∧ Frame p writes s u ∧
      u.regs.get? .PC = some (sitePC base 21) ∧ u.regs.get? .x10 = some status ∧
      u.mem = t.mem ∧ u.regs.get? .x2 = t.regs.get? .x2 := by
  let a := linearState base start t .descriptor status
  let u := redirect base jump (sitePC base 21) a
  have one : LocalAt p base regions start t a :=
    (frame.context boundary loaded valid even).localLiteral boundary pc (dst := .descriptor)
      shape.statusWrite (show 0#64 + status = status from BitVec.zero_add _)
  have frameA : Frame p writes s a :=
    (((frame.stage base start).trans (Frame.putLocal p writes _ .x10 rfl _)).trans
      (Frame.putLocal p writes _ .PC rfl _))
  have pcA : a.regs.get? .PC = some (sitePC base jump) :=
    (linearPC _ _ _ _ _).trans (congrArg some (shape.sequential base))
  have two : LocalAt p base regions jump a u :=
    (frameA.context boundary loaded valid even).localJump boundary pcA shape.transfer
  have same (r : Register) (outPC : r ≠ .PC) (outNext : r ≠ .nextPC) :
      u.regs.get? r = a.regs.get? r :=
    (read_put_other _ .PC r _ outPC).trans
      ((read_put_other _ .nextPC r _ outNext).trans (read_put_other _ .nextPC r _ outNext))
  have statusA : a.regs.get? .x10 = some status := linearGet base start t .descriptor status
  have stackA : a.regs.get? .x2 = t.regs.get? .x2 :=
    (read_put_other _ .PC .x2 _ (by decide)).trans
      ((read_put_other _ .x10 .x2 _ (by decide)).trans (read_put_other _ .nextPC .x2 _ (by decide)))
  have oneEvent : observation base start t = publicEvent base job sp out start := cleanAccess shape.cleanStart
  have twoEvent : observation base jump a = publicEvent base job sp out jump := cleanAccess shape.cleanJump
  have localPath : LocalPath p base regions [start, jump] ([start, jump].map (publicEvent base job sp out)) t u := by
    simp only [List.map_cons, List.map_nil, ← oneEvent, ← twoEvent]
    exact .step one (.step two (.done u))
  exact ⟨u, localPath, frameA.redirect _ _ _, read_put _ _ _,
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

theorem outputZero {p : Placement} {base out : Address} {s t : Machine} {writes regions : List Region}
    (boundary : Boundary p s base writes) (frame : Frame p writes s t)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : t.regs.get? .PC = some (sitePC base 15))
    (output : MismatchOutput p s out writes) (protectedOut : (⟨out, 8⟩ : Region) ∈ regions) (ptr : t.regs.get? .x13 = some out) :
    let u := put (patchWord (staged base 15 t) (p.physical out) 0) .PC (sequentialTarget base 15)
    LocalAt p base regions 15 t u ∧ Frame p writes s u ∧ u.regs.get? .PC = some (sitePC base 16) ∧
      u.mem = (patchWord t (p.physical out) 0).mem ∧ u.regs.get? .x2 = t.regs.get? .x2 := by
  intro u
  let a := staged base 15 t
  have rd (v : Machine) (same : v.regs = t.regs) :
      (rX_bits (.Regidx 13)).run (staged base 15 v) = .ok out (staged base 15 v) := by
    have pre : v.regs.get? .x13 = some out := by rwa [same]
    have atReg : (staged base 15 v).regs.get? .x13 = some out :=
      (read_put_other v .nextPC .x13 _ (by decide)).trans pre
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x13 out atReg]
  have zero (v : Machine) : (rX_bits (.Regidx 0)).run (staged base 15 v) =
      .ok 0 (staged base 15 v) := rfl
  have effective : out + sign_extend (m := 64) (0 : BitVec 12) = out := BitVec.add_zero _
  have stagedFrame := frame.stage base 15
  have stored : LocalAt p base regions 15 t u :=
    (frame.context boundary loaded valid even).localStore boundary pc StoreSite.mismatch protectedOut
      output.span ⟨output.grant, output.aligned, output.contiguous⟩ effective rd (fun v _ => zero v)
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
