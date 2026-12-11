import Proofs.ByteComparisonRISCV64Boundary
import Proofs.ByteEqualityRISCV64Schedule

namespace Libp2p.ByteComparison.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.Copy.RISCV64 (applyPeers applyPeers_regs)
open Libp2p.VarintPut.RISCV64 (patchByte patchWord)
abbrev Peer := Libp2p.Copy.RISCV64.Peer

structure PeerSafe (p : Placement) (base : Address) (regions : List Region) (a : Address) : Prop where
  ordinary : p.ordinary a
  wrapperCode : ∀ x, (⟨base, executableExtent⟩ : Region).Contains x → p.physical x ≠ a
  leafCode : ∀ x, (⟨callee base, ByteEquality.RISCV64.executableExtent⟩ : Region).Contains x → p.physical x ≠ a
  data : ∀ r ∈ regions, ∀ x, r.Contains x → p.physical x ≠ a

def SafeBatch (p : Placement) (base : Address) (regions : List Region) (peers : List Peer) : Prop :=
  ∀ peer ∈ peers, PeerSafe p base regions peer.1

structure Context (p : Placement) (base : Address) (initial state : Machine) : Prop where
  stable : Stable p initial state
  image : ImageMapped (p.view state) base
  valid : (⟨base, executableExtent⟩ : Region).Valid
  even : base.toNat % 2 = 0

theorem Frame.context {p : Placement} {base : Address} {writes : List Region} {s t : Machine}
    (frame : Frame p writes s t) (boundary : Boundary p s base writes)
    (image : ImageMapped (p.view s) base) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (even : base.toNat % 2 = 0) : Context p base s t :=
  ⟨frame.stable, frame.image_preserved boundary image, valid, even⟩

theorem Stable.peer {p : Placement} {s t : Machine} (stable : Stable p s t)
    (peer : Peer) (ordinary : p.ordinary peer.1) : Stable p s (patchByte t peer.1 peer.2) :=
  ⟨stable.registers, stable.ram.trans (RAMFrame.insert ordinary _),
    stable.tags, stable.effects, stable.cycles, stable.choices⟩

theorem Context.peer {p : Placement} {base : Address} {regions : List Region} {s t : Machine}
    (ctx : Context p base s t) (peer : Peer) (safe : PeerSafe p base regions peer.1) :
    Context p base s (patchByte t peer.1 peer.2) := by
  refine ⟨ctx.stable.peer peer safe.ordinary, ?_, ctx.valid, ctx.even⟩
  intro i hi
  have inside : (⟨base, executableExtent⟩ : Region).Contains (base + BitVec.ofNat 64 i) := by
    apply Libp2p.VarintLength.RISCV64.region_contains_offset _ ctx.valid _
    have imageSize : RISCV64.image.length = 78 := by decide +kernel
    rw [imageSize] at hi
    exact Nat.lt_trans hi (show 78 < executableExtent by decide)
  exact (Libp2p.VarintLength.RISCV64.view_patch_peer p t peer.1 _ peer.2
    (safe.wrapperCode _ inside)).trans (ctx.image i hi)

theorem Context.peers {p : Placement} {base : Address} {regions : List Region} {s t : Machine}
    (ctx : Context p base s t) (peers : List Peer) (safe : SafeBatch p base regions peers) :
    Context p base s (applyPeers t peers) := by
  induction peers generalizing t with
  | nil => exact ctx
  | cons w rest ih =>
    exact ih (ctx.peer w (safe w (by simp))) (fun q hq => safe q (by simp [hq]))

theorem Context.codeAt {p : Placement} {s t : Machine} {base : Address}
    {writes : List Region} (ctx : Context p base s t) (boundary : Boundary p s base writes)
    {i : Index} (pc : t.regs.get? .PC = some (sitePC base i)) : CodeAt (p.view t) base i t := by
  have bounds := (site_bounds (siteMember i)).1
  have word : Span ⟨base, executableExtent⟩ (sitePC base i) 4 := code_span base ctx.valid _ 4 bounds
  have lower : Span ⟨base, executableExtent⟩ (sitePC base i) 2 :=
    code_span base ctx.valid _ 2 (by omega)
  have upper : Span ⟨base, executableExtent⟩ (sitePC base i + 2#64) 2 := by
    change Span ⟨base, executableExtent⟩
      (base + BitVec.ofNat 64 (siteAt i).offset + BitVec.ofNat 64 2) 2
    rw [Libp2p.VarintLength.RISCV64.address_offset]
    exact code_span base ctx.valid _ 2 (by omega)
  obtain ⟨compressed, landing⟩ := boundary.profile t ctx.stable
  exact ⟨ctx.image, ctx.even, compressed, landing, pc,
    (boundary.fetch t ctx.stable _ _ (Or.inr rfl) word).ordinary,
    (boundary.fetch t ctx.stable _ _ (Or.inl rfl) lower).ordinary,
    (boundary.fetch t ctx.stable _ _ (Or.inl rfl) upper).ordinary⟩

theorem SafeBatch.load {p : Placement} {base address : Address} {regions : List Region}
    {s : Machine} {peers : List Peer} {r : Region} {n : Nat}
    (safe : SafeBatch p base regions peers) (registered : r ∈ regions) (readable : Span r address n) :
    mappedBytes (p.view (applyPeers s peers)) address n = mappedBytes (p.view s) address n :=
  Libp2p.VarintLength.RISCV64.mappedBytes_peers p s address n peers
    (fun peer hp i hi => (safe peer hp).data r registered _ (readable i hi))

theorem SafeBatch.store {p : Placement} {base address : Address} {regions : List Region}
    {s : Machine} {peers : List Peer} {r : Region}
    (safe : SafeBatch p base regions peers) (registered : r ∈ regions) (writable : Span r address 8)
    (contiguous : ∀ i < 8, p.physical (address + BitVec.ofNat 64 i) = p.physical address + BitVec.ofNat 64 i)
    (word : Address) :
    patchWord (applyPeers s peers) (p.physical address) word =
      applyPeers (patchWord s (p.physical address) word) peers := by
  apply Libp2p.VarintLength.RISCV64.patchWord_commute_peers
  intro peer hp i hi
  rw [← contiguous i hi]
  exact ((safe peer hp).data r registered _ (writable i hi)).symm

structure LocalAt (p : Placement) (base : Address) (regions : List Region) (i : Index)
    (s t : Machine) : Prop where
  fetched : Fetched base i s t
  replay : ∀ peers, SafeBatch p base regions peers →
    Fetched base i (applyPeers s peers) (applyPeers t peers)

private def resultValue {α ε : Type} : EStateM.Result ε Machine α → Option α
  | .ok value _ => some value
  | .error _ _ => none

private theorem readReg_value {s t : Machine} (same : s.regs = t.regs)
    (r : Register) (convert : RegisterType r → Address) :
    resultValue (((do let v ← LeanRV64D.readReg r; pure (convert v)) : SailM Address).run s) =
      resultValue (((do let v ← LeanRV64D.readReg r; pure (convert v)) : SailM Address).run t) := by
  unfold LeanRV64D.readReg PreSail.readReg
  simp only [run_bind]
  have getS : (get : SailM Machine).run s = .ok s s := rfl
  have getT : (get : SailM Machine).run t = .ok t t := rfl
  rw [getS, getT]
  simp only [same]
  cases t.regs.get? r <;> rfl

private theorem rX_value {s t : Machine} (same : s.regs = t.regs) (reg : regidx) :
    resultValue ((rX_bits reg).run s) = resultValue ((rX_bits reg).run t) := by
  cases reg with
  | Regidx idx =>
    change resultValue ((rX (.Regno (Sail.BitVec.toNatInt idx).toNat)).run s) =
      resultValue ((rX (.Regno (Sail.BitVec.toNatInt idx).toNat)).run t)
    generalize (Sail.BitVec.toNatInt idx).toNat = num
    unfold rX
    dsimp only
    split <;> first | rfl | exact readReg_value same _ _

theorem observation_peers (s : Machine) (base : Address) (i : Index) (peers : List Peer) :
    observation base i (applyPeers s peers) = observation base i s := by
  unfold observation accessAt
  split
  · rename_i offset reg _ _ width _
    have values := rX_value (applyPeers_regs s peers) reg
    cases resultA : (rX_bits reg).run (applyPeers s peers) <;>
      cases resultB : (rX_bits reg).run s <;>
      simp only [resultA, resultB, resultValue, reduceCtorEq, Option.some.injEq] at values ⊢ <;>
      first | contradiction | rfl | simp only [values]
  · rename_i _ _ reg _ _
    have values := rX_value (applyPeers_regs s peers) reg
    cases resultA : (rX_bits reg).run (applyPeers s peers) <;>
      cases resultB : (rX_bits reg).run s <;>
      simp only [resultA, resultB, resultValue, reduceCtorEq, Option.some.injEq] at values ⊢ <;>
      first | contradiction | rfl | simp only [values]
  · rfl

end Libp2p.ByteComparison.RISCV64
