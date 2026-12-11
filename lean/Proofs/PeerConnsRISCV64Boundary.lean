import Models.PeerConnsRISCV64Contract
import Proofs.PeerConnsRISCV64Fetch
import Proofs.PeerConnsRISCV64RAM

namespace Libp2p.PeerConns.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (address_offset)

theorem Stable.refl (placement : Placement) (s : Machine) :
    Stable placement s s := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, RAMFrame.refl _ _⟩

theorem Stable.put {placement : Placement} {s t : Machine} (stable : Stable placement s t)
    (r : Register) (v : RegisterType r) (changed : volatile r = true) :
    Stable placement s (put t r v) := by
  refine ⟨?_, stable.tags, stable.effects, stable.cycles, stable.choices, stable.memory⟩
  intro u preserved
  rw [read_put_other]
  · exact stable.registers u preserved
  · intro equal
    subst u
    rw [changed] at preserved
    contradiction

theorem Stable.codeImage {placement : Placement} {s t : Machine} {base : Address}
    (same : t.mem = s.mem) (image : ImageMapped (placement.view s) base) :
    ImageMapped (placement.view t) base := by
  simpa only [ImageMapped, Placement.view, same] using image

theorem fetch_for_boundary {placement : Placement} {s t : Machine}
    {base state query output stop : Address} {extent table count : Nat} {site : Site}
    (boundary : Boundary placement s base state query output stop extent table count)
    (stable : Stable placement s t) (image : ImageMapped (placement.view t) base)
    (listed : site ∈ sites) (pc : t.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset)) :
    (fetch ()).run t = .ok (Encoding.fetchResult site.encoding) t := by
  obtain ⟨bound, _, _⟩ := site_bounds listed
  have whole := code_span base boundary.code site.offset 4 bound
  have low := code_span base boundary.code site.offset 2 (by omega)
  have high : Span ⟨base, executableExtent⟩
      (base + BitVec.ofNat 64 site.offset + 2#64) 2 := by
    change Span _ (base + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 2) 2
    rw [address_offset]
    exact code_span base boundary.code (site.offset + 2) 2 (by omega)
  have compressed := (boundary.profile t stable).1
  exact fetch_site image boundary.even compressed listed pc
    (boundary.fetch t stable _ 4 (Or.inr rfl) whole).ordinary
    (boundary.fetch t stable _ 2 (Or.inl rfl) low).ordinary
    (boundary.fetch t stable _ 2 (Or.inl rfl) high).ordinary

theorem step_for_boundary {placement : Placement} {s t updated : Machine}
    {base state query output stop target : Address} {extent table count : Nat} {site : Site}
    (boundary : Boundary placement s base state query output stop extent table count)
    (stable : Stable placement s t) (image : ImageMapped (placement.view t) base)
    (listed : site ∈ sites) (pc : t.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
    (effect : (executeScalar site.scalar).run
      (put t .nextPC (base + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 site.encoding.width)) =
      .ok (.Retire_Success ()) updated)
    (next : updated.regs.get? .nextPC = some target)
    {trace final} (rest : FirstReturn base stop (put updated .PC target) trace final) :
    FirstReturn base stop t (observe base site t :: trace) final := by
  obtain ⟨compressed, landing⟩ := boundary.profile t stable
  have notReturned : t.regs.get? .PC ≠ some stop := by
    rw [pc]
    exact fun hit => boundary.returnOutside site listed (Option.some.inj hit)
  exact .next site notReturned listed pc (fetch_for_boundary boundary stable image listed pc)
    (decoded_with_extensions t compressed landing listed)
    (retire_site listed _ target pc effect next) rest

theorem load64_for_boundary {placement : Placement} {s t : Machine}
    {base state query output stop address ptr displacement : Address} {extent table count : Nat}
    (boundary : Boundary placement s base state query output stop extent table count)
    (stable : Stable placement s t)
    (loan : Borrowed state query table count address 8)
    (aligned : address.toNat % 8 = 0)
    (reg : regidx) (reads : (rX_bits reg).run t = .ok ptr t)
    (location : ptr + displacement = address) :
    (vmem_read reg displacement 8 (.Load .Data) false false false).run t =
      .ok (.Ok (mappedBytes (placement.view t) address 8)) t := by
  obtain ⟨status, mode, mstatus, mprv, user, translation⟩ := boundary.dataProfile t stable
  exact field_vmem_from_RAM reg status mode mstatus mprv user translation
    (boundary.read t stable address 8 loan).ordinary aligned reads location
    (boundary.readUnmasked t stable address 8 loan)

theorem phase_for_boundary {placement : Placement} {s t : Machine}
    {base state query output stop address ptr : Address} {extent table count : Nat}
    (boundary : Boundary placement s base state query output stop extent table count)
    (stable : Stable placement s t)
    (loan : Borrowed state query table count address 4)
    (aligned : address.toNat % 4 = 0)
    (reads : (rX_bits (.Regidx 5)).run t = .ok ptr t)
    (location : ptr + 4#64 = address) :
    (vmem_read (.Regidx 5) 4#64 4 (.Load .Data) false false false).run t =
      .ok (.Ok (mappedBytes (placement.view t) address 4)) t := by
  obtain ⟨status, mode, mstatus, mprv, user, translation⟩ := boundary.dataProfile t stable
  exact phase_vmem_from_RAM (.Regidx 5) status mode mstatus mprv user translation
    (boundary.read t stable address 4 loan).ordinary aligned reads location
    (boundary.readUnmasked t stable address 4 loan)

end Libp2p.PeerConns.RISCV64
