import Proofs.ByteComparisonRISCV64Locality
import Proofs.ByteComparisonRISCV64Registers

namespace Libp2p.ByteComparison.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.Copy.RISCV64 (GPR applyPeers applyPeers_regs put_peers)

theorem Stable.stage {p : Placement} {initial t : Machine} (stable : Stable p initial t)
    (base : Address) (i : Index) : Stable p initial (staged base i t) :=
  stable.trans (Stable.putLocal _ _ .nextPC rfl _)

theorem CodeAt.ofRetired {mapping : LinuxMapping}
    {base : Address} {i : Index} {s t : Machine} (code : CodeAt mapping base i s)
    (retired : (retireDecoded (siteAt i).encoding.width (siteAt i).instr).run s = .ok true t) :
    Fetched base i s t :=
  ⟨code.pc, fetch_site code.image code.baseEven code.compressed (siteMember i)
    code.pc code.word code.lower code.higher,
    decoded_with_extensions s code.compressed code.landing (siteMember i), retired⟩

theorem Context.localRegisters {p : Placement} {base : Address} {writes regions : List Region}
    {s t : Machine} {i : Index} (ctx : Context p base s t) (boundary : Boundary p s base writes)
    (pc : t.regs.get? .PC = some (sitePC base i)) (transition : Machine → Machine)
    (commute : ∀ state peers, transition (applyPeers state peers) = applyPeers (transition state) peers)
    (step : ∀ u, u.regs = t.regs → Stable p s u → CodeAt (p.view u) base i u →
      Fetched base i u (transition u)) :
    LocalAt p base regions i t (transition t) := by
  refine ⟨step t rfl ctx.stable (ctx.codeAt boundary pc), ?_⟩
  intro peers safe
  have moved := ctx.peers peers safe
  have same := applyPeers_regs t peers
  rw [← commute]
  exact step _ same moved.stable (moved.codeAt boundary (by rwa [same]))

theorem Context.localStack {p : Placement} {base sp : Address} {writes regions : List Region}
    {s t : Machine} {i : Index} {op : Address → Address}
    (ctx : Context p base s t) (boundary : Boundary p s base writes)
    (pc : t.regs.get? .PC = some (sitePC base i))
    (which : Immediate i (.Regidx 2) (.Regidx 2) op) (pointer : t.regs.get? .x2 = some sp) :
    LocalAt p base regions i t (stackStep base i t (op sp)) := by
  apply ctx.localRegisters boundary pc (fun u => stackStep base i u (op sp))
  · intro u peers
    simp only [stackStep, staged, put_peers]
  · intro u same _ code
    exact stackAdjust code which (by rwa [same])

def testState (base : Address) (i target : Index) (tested : Bool) (s : Machine) : Machine :=
  if tested then redirect base i (sitePC base target) s
  else put (staged base i s) .PC (sequentialTarget base i)

set_option Elab.async false
set_option maxRecDepth 4000
theorem Context.localBranch {p : Placement} {base x y : Address} {writes regions : List Region}
    {s t : Machine} {i target : Index} {disp : BitVec 13} {left right : GPR}
    {pred : Address → Address → Prop} [Decidable (pred x y)]
    (ctx : Context p base s t) (boundary : Boundary p s base writes)
    (pc : t.regs.get? .PC = some (sitePC base i))
    (which : Branch i disp (.Regidx left.index) (.Regidx right.index) target pred)
    (lhs : left.get t = some x) (rhs : right.get t = some y) :
    LocalAt p base regions i t (testState base i target (decide (pred x y)) t) := by
  apply ctx.localRegisters boundary pc (testState base i target (decide (pred x y)))
  · intro u peers
    unfold testState
    split <;> simp only [redirect, staged, put_peers]
  · intro u same stable code
    have getSame (r : GPR) : r.get u = r.get t := by cases r <;> simp only [GPR.get, same]
    have l := readStaged left (base := base) (i := i) ((getSame left).trans lhs)
    have r := readStaged right (base := base) (i := i) ((getSame right).trans rhs)
    have extension := (boundary.profile _ (stable.stage base i)).1
    by_cases taken : pred x y
    · have path := code.taken which l r (sitePC_even ctx.even target) extension taken
      simpa only [testState, decide_eq_true taken, if_true] using path
    · have path := code.fallthrough which l r (sitePC_even ctx.even target) extension taken
      simpa only [testState, decide_eq_false taken, Bool.false_eq_true, if_false] using path

theorem Context.localJump {p : Placement} {base : Address} {writes regions : List Region}
    {s t : Machine} {i : Index} {disp : BitVec 21}
    (ctx : Context p base s t) (boundary : Boundary p s base writes)
    (pc : t.regs.get? .PC = some (sitePC base i)) (which : Jump i disp) :
    LocalAt p base regions i t (redirect base i (sitePC base 21) t) := by
  apply ctx.localRegisters boundary pc (redirect base i (sitePC base 21))
  · intro u peers
    simp only [redirect, staged, put_peers]
  · intro u _ stable code
    exact code.ofRetired (retireJump which code.pc (sitePC_even ctx.even 21)
      (boundary.profile _ (stable.stage base i)).1)

theorem Context.localReturn {p : Placement} {base ra : Address} {writes regions : List Region} {s t : Machine}
    (ctx : Context p base s t) (boundary : Boundary p s base writes)
    (pc : t.regs.get? .PC = some (sitePC base 23)) (link : t.regs.get? .x1 = some ra)
    (even : Sail.BitVec.access ra 0 = 0#1) : LocalAt p base regions 23 t (redirect base 23 ra t) := by
  apply ctx.localRegisters boundary pc (redirect base 23 ra)
  · intro u peers
    simp only [redirect, staged, put_peers]
  · intro u same stable code
    obtain ⟨c, l⟩ := boundary.profile _ (stable.stage base 23)
    exact code.ofRetired (retireReturn code.pc (by rwa [same]) even c l)


theorem Context.localWriteGPR {p : Placement} {base value : Address} {writes regions : List Region}
    {s t : Machine} {i : Index} (ctx : Context p base s t) (boundary : Boundary p s base writes)
    (pc : t.regs.get? .PC = some (sitePC base i)) (dst : GPR)
    (effect : ∀ u, u.regs = t.regs →
      (Libp2p.Copy.RISCV64.executeScalar (siteAt i).scalar).run (staged base i u) =
        .ok (.Retire_Success ()) (dst.set (staged base i u) value)) :
    LocalAt p base regions i t
      (put (dst.set (staged base i t) value) .PC (sequentialTarget base i)) := by
  apply ctx.localRegisters boundary pc (fun u =>
    put (dst.set (staged base i u) value) .PC (sequentialTarget base i))
  · intro u peers
    simp only [staged, GPR.set, put_peers]
  · intro u same _ code
    exact code.linear (effect u same) ((dst.setNextPC _ _).trans (read_put _ _ _))

theorem Context.localLiteral {p : Placement} {base value : Address} {writes regions : List Region}
    {s t : Machine} {i : Index} (ctx : Context p base s t) (boundary : Boundary p s base writes)
    (pc : t.regs.get? .PC = some (sitePC base i)) {op : Address → Address} {dst : GPR}
    (which : Immediate i (.Regidx 0) (.Regidx dst.index) op) (computed : op 0 = value) :
    LocalAt p base regions i t
      (put (dst.set (staged base i t) value) .PC (sequentialTarget base i)) := by
  apply ctx.localWriteGPR boundary pc dst
  intro u _
  rw [← computed]
  exact immediateEffect which rfl (dst.write _ _)

theorem Context.localBinary {p : Placement} {base x y : Address} {writes regions : List Region}
    {s t : Machine} {i : Index} (ctx : Context p base s t) (boundary : Boundary p s base writes)
    (pc : t.regs.get? .PC = some (sitePC base i))
    {op : Address → Address → Address} {left right dst : GPR}
    (which : Binary i (.Regidx left.index) (.Regidx right.index) (.Regidx dst.index) op)
    (lhs : left.get t = some x) (rhs : right.get t = some y) :
    LocalAt p base regions i t
      (put (dst.set (staged base i t) (op x y)) .PC (sequentialTarget base i)) := by
  apply ctx.localWriteGPR boundary pc dst
  intro u same
  have getSame (r : GPR) : r.get u = r.get t := by cases r <;> simp only [GPR.get, same]
  exact binaryEffect which (readStaged left ((getSame left).trans lhs))
    (readStaged right ((getSame right).trans rhs)) (dst.write _ _)

theorem Context.localCall {p : Placement} {base : Address} {writes regions : List Region} {s t : Machine}
    (ctx : Context p base s t) (boundary : Boundary p s base writes)
    (pc : t.regs.get? .PC = some (sitePC base 20))
    (even : Sail.BitVec.access (callee base) 0 = 0#1) :
    LocalAt p base regions 20 t (put (put (put (staged base 20 t) .nextPC (callee base)) .x1
      (sequentialTarget base 20)) .PC (callee base)) := by
  apply ctx.localRegisters boundary pc (fun u =>
    put (put (put (staged base 20 u) .nextPC (callee base)) .x1
      (sequentialTarget base 20)) .PC (callee base))
  · intro u peers
    simp only [staged, put_peers]
  · intro u _ stable code
    exact code.call even (boundary.profile _ (stable.stage base 20)).1

end Libp2p.ByteComparison.RISCV64

