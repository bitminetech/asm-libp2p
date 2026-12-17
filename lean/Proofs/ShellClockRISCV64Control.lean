import Proofs.ShellClockRISCV64Return
namespace Libp2p.ShellClock.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v : Machine} {base state stop : Address} {q : Samples}

theorem branch5 (b : Boundary p s base state stop) (l : Live p s base t 5)
    {x : Address} (rc : t.regs.get? .x10 = some x)
     :
    Prefix p base stop state t [event base 5]
      (if x ≠ 0#64 then jumpAdvanced base 5 t (sitePC base 32) else fallthrough base 5 t) := by
  have target : sitePC base 5 + sign_extend (m := 64) (108#13) = sitePC base 32 := by
    change base + 20#64 + 108#64 = base + 128#64
    rw [BitVec.add_assoc]
    rfl
  have h := bne_prefix b l.stable l.image 5 l.pc (.Regidx 10) (.Regidx 0)
    x 0#64 108 rfl
    (fun u regs => reg10 u _ (prep_read rc regs (by decide)))
    (fun u _ => read_x0 u)
    target (evenOffset base 128 b.even (by decide))
  rw [observe_quiet _ _ _ (by decide)] at h
  exact h

theorem branch20 (b : Boundary p s base state stop) (l : Live p s base t 20)
    {x : Address} (rc : t.regs.get? .x10 = some x)
     :
    Prefix p base stop state t [event base 20]
      (if x ≠ 0#64 then jumpAdvanced base 20 t (sitePC base 32) else fallthrough base 20 t) := by
  have target : sitePC base 20 + sign_extend (m := 64) (48#13) = sitePC base 32 := by
    change base + 80#64 + 48#64 = base + 128#64
    rw [BitVec.add_assoc]
    rfl
  have h := bne_prefix b l.stable l.image 20 l.pc (.Regidx 10) (.Regidx 0)
    x 0#64 48 rfl
    (fun u regs => reg10 u _ (prep_read rc regs (by decide)))
    (fun u _ => read_x0 u)
    target (evenOffset base 128 b.even (by decide))
  rw [observe_quiet _ _ _ (by decide)] at h
  exact h

theorem branch29 (b : Boundary p s base state stop) (l : Live p s base t 29)
    {x : Address} (rc : t.regs.get? .x10 = some x)
    (len : t.regs.get? .x11 = some 32#64) :
    Prefix p base stop state t [event base 29]
      (if x ≠ 32#64 then jumpAdvanced base 29 t (sitePC base 32) else fallthrough base 29 t) := by
  have target : sitePC base 29 + sign_extend (m := 64) (12#13) = sitePC base 32 := by
    change base + 116#64 + 12#64 = base + 128#64
    rw [BitVec.add_assoc]
    rfl
  have h := bne_prefix b l.stable l.image 29 l.pc (.Regidx 10) (.Regidx 11)
    x 32#64 12 rfl
    (fun u regs => reg10 u _ (prep_read rc regs (by decide)))
    (fun u regs => reg11 u _ (prep_read len regs (by decide)))
    target (evenOffset base 128 b.even (by decide))
  rw [observe_quiet _ _ _ (by decide)] at h
  exact h

theorem lastBranch (b : Boundary p s base state stop) (l : Live p s base t 28)
    {x : Address} (rc : t.regs.get? .x10 = some x) :
    ∃ u, Prefix p base stop state t [event base 28,event base 29] u ∧
      Live p s base u (if x = 32#64 then 30 else 32) ∧ u.mem = t.mem := by
  let m := writeAdvanced base 28 t .x11 32#64
  have next : Live p s base m 29 := l.written .x11 _ rfl rfl
  have h := constant_prefix b l.stable l.image 28 l.pc (.Regidx 11) .x11 (by decide) rfl 32 rfl put11
  rw [observe_quiet _ _ _ (by decide)] at h
  have value : m.regs.get? .x10 = some x := by
    simp (disch := decide) only [m,writeAdvanced,finishAt,prepared,read_put_other,rc]
  have step := branch29 b next value (read_written_same _ _ _ _ _ (by decide))
  by_cases eq : x = 32#64
  · rw [if_neg (fun ne => ne eq)] at step
    rw [if_pos eq]
    exact ⟨_,h.append step,next.fallen rfl,rfl⟩
  · rw [if_pos eq] at step
    rw [if_neg eq]
    exact ⟨_,h.append step,next.jumped,rfl⟩

theorem ready {i : Fin 34} (b : Boundary p s base state stop)
    (l : Live p s base t i) (args : arguments state t i)
    (atCall : i = 4 ∨ i = 19 ∨ i = 27) : Ready base state t i := by
  obtain ⟨sp,ptr,align⟩ := b.stack
  have fet := fetch_for_boundary b l.stable l.image (siteAt_mem i) l.pc
  have dec := decoded_with_extensions t (b.multiply _ l.stable) (b.zmmul _ l.stable)
    (b.profile t l.stable).2 (siteAt_mem i)
  refine ⟨l.pc,args,⟨sp,(l.stable.registers .x2 rfl).trans ptr,align⟩,?_,?_⟩
  all_goals rcases atCall with rfl|rfl|rfl
  all_goals first | exact fet | exact dec

end Libp2p.ShellClock.RISCV64
