import Models.ShellFlushRISCV64Linked
import Proofs.ShellFlushRISCV64Compact
import Proofs.ShellFlushRISCV64Count
import Proofs.ShellFlushRISCV64Notify
import Proofs.ShellFlushRISCV64Drop
import Proofs.ShellFlushRISCV64Start
namespace Libp2p.ShellFlush.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}


theorem descriptorPos (b : Boundary p s base state stop) :
    (descriptor state).toNat + 48 ≤ 2^64 ∧ (descriptor state).toNat % 8 = 0 := by
  have lo := b.reserve
  have h := b.stackAligned
  unfold descriptor Args.frame
  rw [BitVec.toNat_add,BitVec.toNat_sub_of_le (by rw [BitVec.le_def];exact lo)]
  change ((state.sp.toNat - 160 + 112)%2^64) + 48 ≤ 2^64 ∧
    (state.sp.toNat - 160 + 112)%2^64%8 = 0
  omega

theorem payloadPos (b : Boundary p s base state stop) (linked : Linked p s base state) :
    (payload state).toNat = state.ctx.toNat+32 ∧
    (payload state).toNat+state.used < 2^64 ∧ (payload state).toNat%8 = 0 := by
  have h := b.stateAligned
  have hi := linked.addressable
  unfold Args.extent at hi
  simp only [payload,BitVec.toNat_add,show (32 : Word).toNat = 32 by decide]
  omega

theorem Same.allOwned (h : Same (Temp p state) t u) : Same (owned p state) t u :=
  fun _ away => h _ (fun yes => away (.inl yes))

theorem Same.code (h : Same (owned p state) s t) {addr : Word} {n : Nat}
    (free : Separate p state addr n) (i : Nat) (hi : i < n) :
    (p.view t).byteAt (addr+word i) = (p.view s).byteAt (addr+word i) :=
  congrArg (fun x : Option (BitVec 8) => x.getD 0) (h _ (free i hi))

theorem afterWrite (b : Boundary p s base state stop) (linked : Linked p s base state)
    (h : Same (owned p state) s t) : ImageMapped (p.view t) base :=
  fun i hi => (Same.code h linked.codeFree i hi).trans (b.image i hi)

theorem stack16 (b : Boundary p s base state stop) : state.frame.toNat%16 = 0 := by
  have lo := b.reserve
  have ok := b.stackAligned
  rw [Args.frame,BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact lo)]
  change (state.sp.toNat - 160) % 16 = 0
  omega

variable {n e : Nat}

theorem invoked49Stable (h : Stable p s t) : Stable p s (invoked49 base t) :=
  (((h.put .nextPC _ rfl).put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl

theorem invoked49Regs (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (invoked49 base t).regs.get? r = t.regs.get? r := by
  simp only [invoked49,prepared,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ next,
    read_put_other _ _ _ _ ra]

theorem invoked49Link (base : Word) (t : Machine) :
    (invoked49 base t).regs.get? .x1 = some (base+200#64) := by
  rw [invoked49,read_put_other _ _ _ _ (by decide : Register.x1 ≠ Register.PC),read_put]

theorem invoked59Stable (h : Stable p s t) : Stable p s (invoked59 base t) :=
  (((h.put .nextPC _ rfl).put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl

theorem invoked59Regs (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (invoked59 base t).regs.get? r = t.regs.get? r := by
  simp only [invoked59,prepared,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ next,
    read_put_other _ _ _ _ ra]

theorem invoked59Link (base : Word) (t : Machine) :
    (invoked59 base t).regs.get? .x1 = some (base+240#64) := by
  rw [invoked59,read_put_other _ _ _ _ (by decide : Register.x1 ≠ Register.PC),read_put]

theorem invoked69Stable (h : Stable p s t) : Stable p s (invoked69 base t) :=
  (((h.put .nextPC _ rfl).put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl

theorem invoked69Regs (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (invoked69 base t).regs.get? r = t.regs.get? r := by
  simp only [invoked69,prepared,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ next,
    read_put_other _ _ _ _ ra]

theorem invoked69Link (base : Word) (t : Machine) :
    (invoked69 base t).regs.get? .x1 = some (base+280#64) := by
  rw [invoked69,read_put_other _ _ _ _ (by decide : Register.x1 ≠ Register.PC),read_put]

theorem moveOutside (base : Word) (i : Copy.RISCV64.Index) :
    Copy.RISCV64.sitePC (moveBase base) i ≠ base+200 := by
  have distinct : ∀ i : Copy.RISCV64.Index, 320#64 + word (Copy.RISCV64.siteAt i).offset ≠ 200#64 := by decide +kernel
  intro eq
  unfold Copy.RISCV64.sitePC moveBase at eq
  rw [BitVec.add_assoc] at eq
  exact distinct i ((BitVec.add_right_inj _).mp eq)

theorem eventOutside (base : Word) (i : ShellConnEvent.RISCV64.Site) (mem : i ∈ ShellConnEvent.RISCV64.sites) :
    eventBase base + word i.offset ≠ base+240 := by
  have distinct : ∀ i ∈ ShellConnEvent.RISCV64.sites, (18446744073709551424#64) + word i.offset ≠ 240#64 := by decide +kernel
  intro eq
  rw [eventBase,BitVec.sub_eq_add_neg] at eq
  rw [BitVec.add_assoc] at eq
  exact distinct i mem ((BitVec.add_right_inj _).mp eq)

theorem dropOutside (base : Word) (i : ShellDrop.RISCV64.Site) (mem : i ∈ ShellDrop.RISCV64.sites) :
    dropBase base + word i.offset ≠ base+280 := by
  have distinct : ∀ i ∈ ShellDrop.RISCV64.sites, (18446744073709551488#64) + word i.offset ≠ 280#64 := by decide +kernel
  intro eq
  rw [dropBase,BitVec.sub_eq_add_neg] at eq
  rw [BitVec.add_assoc] at eq
  exact distinct i mem ((BitVec.add_right_inj _).mp eq)

end Libp2p.ShellFlush.RISCV64
