import Proofs.OutDropRISCV64Boundary
import Proofs.ConnHandleRISCV64Boundary

noncomputable section

namespace Libp2p.OutDrop.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine)
open VarintLength.RISCV64 (address_offset patchWord)

set_option maxRecDepth 15000

def advanceRegister (base : Address) (i : Fin 30) (s : Machine) (reg : Register)
    (value : RegisterType reg) : Machine :=
  put (put (prepare base i s) reg value) .PC (sequential base i)

theorem nextPC (base : Address) (i j : Fin 30)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    sequential base i = sitePC base j := by
  unfold sequential sitePC
  rw [address_offset, adjacent]

theorem advanceStable {p : Placement} {s t : Machine} (h : Stable p s t)
    (base : Address) (i : Fin 30) (reg : Register) (value : RegisterType reg)
    (allowed : volatile reg = true) : Stable p s (advanceRegister base i t reg value) :=
  ((h.put .nextPC _ rfl).put reg value allowed).put .PC _ rfl

theorem advancedReg {base : Address} {i : Fin 30} {s : Machine} {r : Register}
    (v : RegisterType r) (noPC : r ≠ .PC) :
    (advanceRegister base i s r v).regs.get? r = some v :=
  (read_put_other _ _ _ _ noPC).trans (read_put _ _ _)

theorem advancedOther {base : Address} {i : Fin 30} {s : Machine} {r other : Register}
    (v : RegisterType r) (noPC : other ≠ .PC) (noNext : other ≠ .nextPC) (different : other ≠ r) :
    (advanceRegister base i s r v).regs.get? other = s.regs.get? other :=
  (read_put_other _ _ _ _ noPC).trans ((read_put_other _ _ _ _ different).trans
    (read_put_other _ _ _ _ noNext))

structure AtSite (c : Call) (p : Placement) (before s : Machine) (i : Fin 30) : Prop where
  stable : Stable p before s
  loaded : Loaded c p s
  pc : s.regs.get? .PC = some (sitePC c.base i)

theorem Entry.initial {c : Call} {p : Placement} {s : Machine} (entry : Entry c p s) :
    AtSite c p s s 0 :=
  ⟨.refl _ _, ⟨entry.wrapper, entry.copyImage⟩, by simpa [sitePC, siteAt, sites] using entry.pc⟩

theorem AtSite.register {c : Call} {p : Placement} {before s : Machine} {i j : Fin 30}
    (here : AtSite c p before s i) (r : Register) (v : RegisterType r)
    (allowed : volatile r = true)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    AtSite c p before (advanceRegister c.base i s r v) j :=
  ⟨advanceStable here.stable _ _ _ _ allowed, here.loaded.memory rfl,
    (read_put _ _ _).trans (congrArg some (nextPC _ _ _ adjacent))⟩

theorem loadWord {c : Call} {p : Placement} {s t : Machine} {i : Fin 30}
    (entry : Entry c p s) (here : AtSite c p s t i)
    (src dst : regidx) (r : Register) (castWord : Address → RegisterType r) (imm : BitVec 12)
    (pointer address : Address)
    (instruction : (siteAt i).scalar = .LOAD (imm, src, dst, false, 8))
    (known : (rX_bits src).run (prepare c.base i t) = .ok pointer (prepare c.base i t))
    (allowed : c.readable address) (effective : pointer + imm.signExtend 64 = address)
    (aligned : address.toNat % 8 = 0)
    (write : ∀ value, (wX_bits dst value).run (prepare c.base i t) =
      .ok () (put (prepare c.base i t) r (castWord value)))
    (notNext : .nextPC ≠ r) :
    fetchedStep c.base i t
      (advanceRegister c.base i t r (castWord (mappedBytes (p.view t) address 8))) := by
  let staged := prepare c.base i t
  have stable := here.stable.put .nextPC (sequential c.base i) rfl
  have access : (8 = 8 ∧ c.readable address) ∨ ∃ region ∈ c.copyInputs, Span region address 8 :=
    .inl ⟨rfl, allowed⟩
  obtain ⟨⟨status, atStatus, mp⟩, user, ⟨mode, modeRun⟩⟩ := entry.dataProfile staged stable
  have ram := (entry.read staged stable address 8 (.inr rfl) access (fun _ => aligned)).ordinary
  have unmasked := entry.unmasked staged stable address 8 access
  have read := WakeAt.RISCV64.input_vmem_from_RAM status mode atStatus mp user modeRun
    ram aligned src known effective unmasked
  have effect : (QEvent.RISCV64.executeScalar (siteAt i).scalar).run staged =
      .ok (.Retire_Success ()) (put staged r (castWord (mappedBytes (p.view t) address 8))) := by
    rw [instruction]
    exact Handle.RISCV64.execute_load _ imm src dst _ _ (write _) read
  exact (entry.ready here.stable here.loaded i here.pc).write_register _ _ notNext effect

end Libp2p.OutDrop.RISCV64
