import Requirements.GsProposalRISCV64
import Proofs.GsProposalRISCV64RAM

noncomputable section
namespace Libp2p.GsProposal.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation)
open Libp2p.VarintLength.RISCV64
  (applyPeerWrites applyPeerWrites_regs patchByte patchWord patchWord_commute_peers
    mappedBytes_peers view_patch_peer put_patch_commute address_offset)

theorem Kept.refl (s : Machine) : Kept s s := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

theorem Kept.trans {s t u : Machine} (st : Kept s t) (tu : Kept t u) : Kept s u :=
  ⟨fun r unchanged => (tu.registers r unchanged).trans (st.registers r unchanged),
    tu.tags.trans st.tags, tu.effects.trans st.effects, tu.cycles.trans st.cycles,
    tu.choices.trans st.choices⟩

theorem Stable.refl (p : Placement) (s : Machine) : Stable p s s :=
  ⟨Kept.refl s, RAMFrame.refl _ _⟩

theorem Stable.put {p : Placement} {s t : Machine} (stable : Stable p s t)
    (r : Register) (value : RegisterType r) (permitted : volatile r = true) :
    Stable p s (put t r value) := by
  refine ⟨stable.1.trans ⟨?_, rfl, rfl, rfl, rfl⟩, stable.2⟩
  intro other unchanged
  apply read_put_other
  intro equal
  subst other
  simp [permitted] at unchanged

theorem Stable.trans {p : Placement} {s t u : Machine} (st : Stable p s t) (tu : Stable p t u) :
    Stable p s u := ⟨st.1.trans tu.1, st.2.trans tu.2⟩

theorem stable_peers (p : Placement) (s : Machine) (writes : List (Address × BitVec 8))
    (ordinary : ∀ w ∈ writes, p.ordinary w.1) : Stable p s (applyPeerWrites s writes) := by
  induction writes generalizing s with
  | nil => exact Stable.refl p s
  | cons w rest ih =>
    have head := ordinary w (by simp)
    have tail : ∀ v ∈ rest, p.ordinary v.1 := by intro v mem; exact ordinary v (by simp [mem])
    change Stable p s (applyPeerWrites (patchByte s w.1 w.2) rest)
    apply Stable.trans ?_ (ih _ tail)
    exact ⟨⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, RAMFrame.insert head w.2⟩

theorem image_peers (p : Placement) (s : Machine) (base : Address)
    (writes : List (Address × BitVec 8)) (loaded : ImageMapped (p.view s) base)
    (apart : ∀ w ∈ writes, ∀ i < image.length, p.physical (base + BitVec.ofNat 64 i) ≠ w.1) :
    ImageMapped (p.view (applyPeerWrites s writes)) base := by
  induction writes generalizing s with
  | nil => exact loaded
  | cons w rest ih =>
    have head := apart w (by simp)
    have tail : ∀ v ∈ rest, ∀ i < image.length, p.physical (base + BitVec.ofNat 64 i) ≠ v.1 := by
      intro v mem; exact apart v (by simp [mem])
    change ImageMapped (p.view (applyPeerWrites (patchByte s w.1 w.2) rest)) base
    apply ih _ ?_ tail
    intro i bound
    rw [view_patch_peer p s w.1 _ w.2 (head i bound)]
    exact loaded i bound

theorem put_peers (s : Machine) (r : LeanRV64D.Register) (v : LeanRV64D.RegisterType r)
    (writes : List (Address × BitVec 8)) :
    put (applyPeerWrites s writes) r v = applyPeerWrites (put s r v) writes := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih =>
    change put (applyPeerWrites (patchByte s w.1 w.2) rest) r v =
      applyPeerWrites (patchByte (put s r v) w.1 w.2) rest
    rw [ih]
    exact congrArg (fun m => applyPeerWrites m rest) (put_patch_commute s w.1 w.2 r v)


def prepared (c : Call) (i : Fin 18) (s : Machine) : Machine :=
  put s .nextPC (sequential c.base i)

def writeAdvanced (c : Call) (i : Fin 18) (s : Machine)
    (reg : Register) (value : RegisterType reg) : Machine :=
  put (put (prepared c i s) reg value) .PC (sequential c.base i)

def stored (p : Placement) (c : Call) (i : Fin 18) (s : Machine) (address value : Address) :
    Machine :=
  put (patchWord (prepared c i s) (p.physical address) value) .PC (sequential c.base i)

def jumpAdvanced (c : Call) (i : Fin 18) (s : Machine) : Machine :=
  put (put (prepared c i s) .nextPC c.stop) .PC c.stop

def ClosedSingle (p : Placement) (c : Call) (i : Fin 18) (s t : Machine) : Prop :=
  ∀ writes, (∀ w ∈ writes, PeerSafe p c w.1) →
    Step c (observation c i s) (applyPeerWrites s writes) (applyPeerWrites t writes)

theorem ClosedSingle.cons {p c i s t u events} (first : ClosedSingle p c i s t)
    (rest : Closed p c t events u) : Closed p c s (observation c i s :: events) u :=
  .next first rest

theorem loaded_code_apart {p c peer} (safe : PeerSafe p c peer) (i : Nat) (inside : i < image.length)
    (valid : (⟨c.base, codeExtent⟩ : Region).Valid) :
    p.physical (c.base + BitVec.ofNat 64 i) ≠ peer := by
  intro hit
  apply safe.2
  refine .inl ⟨_, .inl ?_, hit⟩
  apply VarintLength.RISCV64.region_contains_offset _ valid
  exact Nat.lt_trans inside (show image.length < codeExtent by decide +kernel)

theorem context_after_peers {p c s t} (e : Entry p c s)
    (stable : Stable p s t) (image : ImageMapped (p.view t) c.base)
    (writes : List (Address × BitVec 8)) (safe : ∀ w ∈ writes, PeerSafe p c w.1) :
    Stable p s (applyPeerWrites t writes) ∧ ImageMapped (p.view (applyPeerWrites t writes)) c.base := by
  exact ⟨stable.trans (stable_peers p t writes fun w h => (safe w h).1),
    image_peers p t c.base writes image fun w h i bound => loaded_code_apart (safe w h) i bound e.codeValid⟩

theorem ready {p c s t} (e : Entry p c s) (stable : Stable p s t)
    (loaded : ImageMapped (p.view t) c.base) (i : Fin 18)
    (pc : t.regs.get? .PC = some (sitePC c.base i)) :
    FetchContext (p.view t) t c.base i := by
  have bounds := site_bounds (show siteAt i ∈ sites from List.getElem_mem i.isLt)
  have ring : (⟨c.base, executableExtent⟩ : Region).Valid := by
    have h := e.codeValid
    change c.base.toNat + 112 ≤ 2^64 at h
    change c.base.toNat + 62 ≤ 2^64
    omega
  have word : Span ⟨c.base, executableExtent⟩ (sitePC c.base i) 4 :=
    code_span c.base ring _ _ bounds.1
  have lower : Span ⟨c.base, executableExtent⟩ (sitePC c.base i) 2 :=
    code_span c.base ring _ _ (by omega)
  have higher : Span ⟨c.base, executableExtent⟩ (sitePC c.base i + 2) 2 := by
    change Span ⟨c.base, executableExtent⟩
      (c.base + BitVec.ofNat 64 (siteAt i).offset + BitVec.ofNat 64 2) 2
    rw [address_offset]
    exact code_span c.base ring _ _ (by omega)
  have even : c.base.toNat % 2 = 0 := by have h := e.aligned.1; omega
  exact ⟨loaded, even, e.decodeProfile _ stable, pc,
    (e.fetch t stable _ _ (.inr rfl) word).ordinary,
    (e.fetch t stable _ _ (.inl rfl) lower).ordinary,
    (e.fetch t stable _ _ (.inl rfl) higher).ordinary⟩

theorem observe_peers (c : Call) (i : Fin 18) (s : Machine) (writes : List (Address × BitVec 8)) :
    observation c i (applyPeerWrites s writes) = observation c i s := by
  unfold observation
  rw [applyPeerWrites_regs]

theorem actual_step {p c s t u} (e : Entry p c s) (stable : Stable p s t)
    (loaded : ImageMapped (p.view t) c.base) (i : Fin 18)
    (pc : t.regs.get? .PC = some (sitePC c.base i))
    (handler : (BehaviourPenalty.RISCV64.executeBase (siteAt i).scalar).run (prepared c i t)
      = .ok (.Retire_Success ()) u) (target : Address) (next : u.regs.get? .nextPC = some target) :
    Step c (observation c i t) t (put u .PC target) :=
  ⟨i, (fun hit => e.returnOutside i (Option.some.inj (pc.symm.trans hit))),
    (ready e stable loaded i pc).retire handler target next, rfl⟩

theorem closed_write {p c s t} (e : Entry p c s) (stable : Stable p s t)
    (loaded : ImageMapped (p.view t) c.base) (i : Fin 18)
    (pc : t.regs.get? .PC = some (sitePC c.base i)) (r : Register)
    (v : RegisterType r) (neq : .nextPC ≠ r)
    (handler : ∀ u : Machine, u.regs = (prepared c i t).regs →
      (BehaviourPenalty.RISCV64.executeBase (siteAt i).scalar).run u = .ok (.Retire_Success ()) (put u r v)) :
    ClosedSingle p c i t (writeAdvanced c i t r v) := by
  intro writes safe
  obtain ⟨stable', loaded'⟩ := context_after_peers e stable loaded writes safe
  let u := applyPeerWrites t writes
  have sameRegs : (prepared c i u).regs = (prepared c i t).regs := by
    simp only [u, prepared, put_peers, applyPeerWrites_regs]
  have handler' := handler (prepared c i u) sameRegs
  have action := actual_step e stable' loaded' i
    (show u.regs.get? .PC = some (sitePC c.base i) by simpa only [u, applyPeerWrites_regs] using pc)
    handler' (sequential c.base i) (by simp only [prepared, read_put_other _ _ _ _ neq, read_put])
  simpa only [u, observe_peers, writeAdvanced, prepared, put_peers] using action

theorem closed_return {p c s t} (e : Entry p c s) (stable : Stable p s t)
    (loaded : ImageMapped (p.view t) c.base)
    (pc : t.regs.get? .PC = some (sitePC c.base 17)) (link : t.regs.get? .x1 = some c.stop) :
    ClosedSingle p c 17 t (jumpAdvanced c 17 t) := by
  intro writes safe
  obtain ⟨stable', loaded'⟩ := context_after_peers e stable loaded writes safe
  let u := applyPeerWrites t writes
  have atPC : u.regs.get? .PC = some (sitePC c.base 17) := by simpa only [u, applyPeerWrites_regs] using pc
  have profile := e.decodeProfile _ (stable'.put .nextPC (sequential c.base 17) rfl)
  have handler := VarintLength.RISCV64.execute_return (prepared c 17 u) c.stop (sequential c.base 17)
    (by simpa only [u, prepared, read_put_other _ _ _ _ (by decide : .x1 ≠ .nextPC), applyPeerWrites_regs] using link)
    (read_put _ _ _) e.returnEven profile
  have step := actual_step e stable' loaded' 17 atPC handler c.stop (read_put _ _ _)
  simpa only [u, observe_peers, jumpAdvanced, prepared, put_peers] using step

end Libp2p.GsProposal.RISCV64
