import Proofs.VarintGetRISCV64Boundary

namespace Libp2p.VarintGet.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

structure Access where
  address : Address
  width : Nat
  write : Bool

structure Observation where
  pc : Address
  granules : List (Address × Nat)
  access : Option Access

def granulesAt (pc : Address) (encoding : Encoding) : List (Address × Nat) :=
  if is_aligned_vaddr (.Virtaddr pc) 4 then [(pc, 4)]
  else match encoding with
    | .compressed _ => [(pc, 2)]
    | .base _ => [(pc, 2), (pc + 2#64, 2)]

def dataAt (i : Index) (s : Machine) : Option Access :=
  if i = 0 then (s.regs.get? .x11).map (fun a => ⟨a + 8, 8, false⟩)
  else if i = 1 then (s.regs.get? .x11).map (fun a => ⟨a, 8, false⟩)
  else if i = 8 then (s.regs.get? .x5).map (fun a => ⟨a, 1, false⟩)
  else if i = 28 then (s.regs.get? .x12).map (fun a => ⟨a, 8, true⟩)
  else if i = 29 then (s.regs.get? .x12).map (fun a => ⟨a + 8, 8, true⟩)
  else none

def observe (base : Address) (i : Index) (s : Machine) : Observation :=
  ⟨sitePC base i, granulesAt (sitePC base i) (siteAt i).encoding, dataAt i s⟩

def fetches (events : List Observation) : List (Address × List (Address × Nat)) :=
  events.map fun event => (event.pc, event.granules)

def fetchTrace (base : Address) (sites : List Index) : List (Address × List (Address × Nat)) :=
  sites.map fun site =>
    (sitePC base site, granulesAt (sitePC base site) (siteAt site).encoding)

@[simp] theorem fetches_append (pre tail : List Observation) :
    fetches (pre ++ tail) = fetches pre ++ fetches tail := List.map_append

@[simp] theorem fetchTrace_append (base : Address) (pre tail : List Index) :
    fetchTrace base (pre ++ tail) = fetchTrace base pre ++ fetchTrace base tail := List.map_append

structure ObservedStep (base stop : Address) (s t : Machine) (event : Observation) : Prop where
  index : ∃ i : Index,
    atPC base i s ∧ s.regs.get? .PC ≠ some stop ∧
    (fetch ()).run s = .ok (Encoding.fetchResult (siteAt i).encoding) s ∧
    (siteAt i).encoding.decode.run s = .ok (siteAt i).instr s ∧ Retired i s t ∧
    event = observe base i s

inductive Run (base stop : Address) : Machine → List Observation → Machine → Prop
  | done (s : Machine) : Run base stop s [] s
  | next {s t u : Machine} {event : Observation} {events : List Observation}
      (one : ObservedStep base stop s t event) (rest : Run base stop t events u) :
      Run base stop s (event :: events) u

theorem Run.append {base stop : Address} {s t u : Machine} {pre tail : List Observation}
    (before : Run base stop s pre t) (after : Run base stop t tail u) :
    Run base stop s (pre ++ tail) u := by
  induction before with
  | done => exact after
  | next one _ ih => exact .next one (ih after)

theorem observed {p : Placement} {s t u : Machine} {base source extent output stop : Address}
    {len : Nat} (boundary : Boundary p s base source extent output stop len)
    (stable : Stable p s t) (loaded : ImageMapped (p.view t) base)
    (i : Index) (pc : atPC base i t) (retired : Retired i t u) :
    ObservedStep base stop t u (observe base i t) := by
  obtain ⟨compressed, landing, _⟩ := boundary.profile t stable
  obtain ⟨word, low, high⟩ := stable.site_grants boundary i
  refine ⟨i, pc, ?_, fetch_site loaded boundary.even compressed (siteAt_mem i) pc word low high,
    decoded_site t compressed landing (siteAt_mem i), retired, rfl⟩
  intro eq
  exact boundary.returnOutside i (Option.some.inj (pc.symm.trans eq))

theorem DataProfile.readWord {s : Machine} {mapping : LinuxMapping} {a : Address}
    (profile : DataProfile s) (ram : OrdinaryRead mapping s a 8 (.Load .Data))
    (aligned : a.toNat % 8 = 0) :
    (vmem_read_addr (.Virtaddr a) 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes mapping a 8)) s := by
  obtain ⟨status, mode, known, mp, user, translated⟩ := profile
  exact Discv5.IPLAN.RISCV64.word_vmem_from_RAM status mode known mp user translated ram aligned

theorem DataProfile.readByte {s : Machine} {mapping : LinuxMapping} {a : Address}
    (profile : DataProfile s) (ram : OrdinaryRead mapping s a 1 (.Load .Data)) :
    (vmem_read_addr (.Virtaddr a) 1 (.Load .Data) false false false).run s =
      .ok (.Ok (mapping.byteAt a)) s := by
  obtain ⟨status, mode, known, mp, user, translated⟩ := profile
  exact byte_vmem_from_RAM status mode known mp user translated ram

theorem original_access {p : Placement} {s t : Machine} {base source extent output stop : Address}
    {len : Nat} (boundary : Boundary p s base source extent output stop len) (stable : Stable p s t)
    (pointer : t.regs.get? .x11 = some extent) :
    (vmem_read (.Regidx 11) 8 8 (.Load .Data) false false false).run (prepared base 0 t) =
      .ok (.Ok (mappedBytes (p.view t) (extent + 8) 8)) (prepared base 0 t) := by
  let u := prepared base 0 t
  have sv := stable.prepare base 0
  have profile := (boundary.profile u sv).2.2
  have grant := (boundary.extentRead u sv (extent + 8) (.inr rfl)).ordinary
  have readReg := read_x11 u extent ((prepared_other base 0 t .x11 (by decide)).trans pointer)
  have unmasked := boundary.readUnmasked u sv (extent + 8) (.inr (.inl rfl))
  exact vmem_read_address readReg rfl unmasked (profile.readWord grant boundary.extSecondAligned)

theorem extent_access {p : Placement} {s t : Machine} {base source extent output stop : Address}
    {len : Nat} (boundary : Boundary p s base source extent output stop len) (stable : Stable p s t)
    (pointer : t.regs.get? .x11 = some extent) :
    (vmem_read (.Regidx 11) 0 8 (.Load .Data) false false false).run (prepared base 1 t) =
      .ok (.Ok (mappedBytes (p.view t) extent 8)) (prepared base 1 t) := by
  let u := prepared base 1 t
  have sv := stable.prepare base 1
  have profile := (boundary.profile u sv).2.2
  have grant := (boundary.extentRead u sv extent (.inl rfl)).ordinary
  have readReg := read_x11 u extent ((prepared_other base 1 t .x11 (by decide)).trans pointer)
  have unmasked := boundary.readUnmasked u sv extent (.inl rfl)
  exact vmem_read_address readReg (BitVec.add_zero _) unmasked (profile.readWord grant boundary.extAligned)

theorem source_access {p : Placement} {s t : Machine} {base source extent output stop : Address}
    {len : Nat} (boundary : Boundary p s base source extent output stop len) (stable : Stable p s t)
    (index : Nat) (inside : index < len)
    (pointer : t.regs.get? .x5 = some (source + BitVec.ofNat 64 index)) :
    (vmem_read (.Regidx 5) 0 1 (.Load .Data) false false false).run (prepared base 8 t) =
      .ok (.Ok ((p.view t).byteAt (source + BitVec.ofNat 64 index))) (prepared base 8 t) := by
  let u := prepared base 8 t
  let a := source + BitVec.ofNat 64 index
  have sv := stable.prepare base 8
  have profile := (boundary.profile u sv).2.2
  have grant := (boundary.sourceRead u sv index inside).ordinary
  have readReg := read_x5 u a ((prepared_other base 8 t .x5 (by decide)).trans pointer)
  have unmasked := boundary.readUnmasked u sv a (.inr (.inr ⟨index, inside, rfl⟩))
  exact vmem_read_address readReg (BitVec.add_zero _) unmasked (profile.readByte grant)

theorem output_access {p : Placement} {s t : Machine} {base source extent output stop : Address}
    {len : Nat} (boundary : Boundary p s base source extent output stop len) (stable : Stable p s t)
    (second : Bool) (word : Address) (pointer : t.regs.get? .x12 = some output) :
    let i : Index := if second then 29 else 28
    let a := outputAddress output second
    (vmem_write (.Regidx 12) (if second then 8 else 0) 8 word (.Store .Data) false false false).run
      (prepared base i t) =
        .ok (.Ok true) (VarintPut.RISCV64.patchWord (prepared base i t) (p.physical a) word) := by
  let i : Index := if second then 29 else 28
  let u := prepared base i t
  have sv := stable.prepare base i
  have grant := boundary.write u sv second
  have readReg := read_x12 u output ((prepared_other base i t .x12 (by decide)).trans pointer)
  have addr : output + (if second then (8 : Address) else 0) = outputAddress output second := by
    cases second <;> simp [outputAddress]
  exact vmem_write_address readReg addr grant (boundary.outAligned second)

end Libp2p.VarintGet.RISCV64
