import Proofs.PromiseDropPeerRISCV64Control

noncomputable section
namespace Libp2p.PromiseDropPeer.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation)
open VarintLength.RISCV64 (patchWord applyPeerWrites address_offset region_contains_offset)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {c : Call} {p : Mapping} {s t u v : Machine}


theorem wordAligned (e : Entry c p s) {a : Address} (h : c.writable a) :
    a.toNat % 8 = 0 := by
  obtain ⟨i,hi,rfl⟩ := h
  have fit := peer_field_fits e.geometry hi
  change (c.stateBase + BitVec.ofNat 64 c.offset + BitVec.ofNat 64 (i * recordBytes)).toNat % 8 = 0
  rw [address_offset]
  exact stateAddressAligned e fit (by have := e.geometry.tableAligned; unfold recordBytes; omega)

theorem headerAligned (e : Entry c p s) : c.header.toNat % 8 = 0 := by
  have bound := header_before_records e.geometry
  have fit := e.geometry.tableFits
  exact stateAddressAligned e (o := headerOffset) (by omega) (by decide)

theorem loadAt0 (e : Entry c p s) (stable : Stable p s t) (loaded : Loaded c p t)
    (pc : t.regs.get? .PC = some (sitePC c.base 0))
    (ptr : t.regs.get? .x11 = some c.query)
    (value : mappedBytes (p.view t) c.query 8 = c.key) :
    ∃ u, ClosedStep c p t u (event c 0 (some (false,c.query,8))) ∧ Stable p s u ∧ Loaded c p u ∧
      u.regs.get? .PC = some (sitePC c.base 1) ∧ u.mem = t.mem ∧
      u.regs.get? .x15 = some (c.key) ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x15 → u.regs.get? r = t.regs.get? r := by
  have known := read11 (prepare c.base 0 t) _ ((prepareRead (by decide)).trans ptr)
  have obs : observed c.base (siteAt 0) t = event c 0 (some (false,c.query,8)) := by
    change (⟨_, _, (t.regs.get? .x11).map (fun x => (false,x + 0#64,8))⟩ : Observation) = _
    rw [ptr]
    simp only [Option.map_some,BitVec.add_zero];rfl
  have h := e.closedLoad stable loaded 0 pc (.Regidx 11) (.Regidx 15) .x15 id 0
    c.query c.query rfl known (.inr (.inl rfl)) (BitVec.add_zero _) e.geometry.queryAligned (fun _ => rfl) (by decide) rfl
  dsimp only at h
  rw [obs,value] at h
  exact ⟨_,h.1,h.2.1,h.2.2,advancePc c.base 0 1 t .x15 _ rfl,rfl,
    advanceKnown _ _ _ _ _ (by decide),fun _ h k d => advanceRegOther _ _ _ _ _ h k d⟩

theorem loadAt1 (e : Entry c p s) (stable : Stable p s t) (loaded : Loaded c p t)
    (pc : t.regs.get? .PC = some (sitePC c.base 1))
    (ptr : t.regs.get? .x10 = some c.stateBase)
    (value : mappedBytes (p.view t) c.header 8 = BitVec.ofNat 64 c.offset) :
    ∃ u, ClosedStep c p t u (event c 1 (some (false,c.header,8))) ∧ Stable p s u ∧ Loaded c p u ∧
      u.regs.get? .PC = some (sitePC c.base 2) ∧ u.mem = t.mem ∧
      u.regs.get? .x11 = some (BitVec.ofNat 64 c.offset) ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x11 → u.regs.get? r = t.regs.get? r := by
  have known := read10 (prepare c.base 1 t) _ ((prepareRead (by decide)).trans ptr)
  have obs : observed c.base (siteAt 1) t = event c 1 (some (false,c.header,8)) := by
    change (⟨_, _, (t.regs.get? .x10).map (fun x => (false,x + 1440#64,8))⟩ : Observation) = _
    rw [ptr]
    rfl
  have h := e.closedLoad stable loaded 1 pc (.Regidx 10) (.Regidx 11) .x11 id 1440
    c.stateBase c.header rfl known (.inr (.inr rfl)) (rfl) (headerAligned e) (fun _ => rfl) (by decide) rfl
  dsimp only at h
  rw [obs,value] at h
  exact ⟨_,h.1,h.2.1,h.2.2,advancePc c.base 1 2 t .x11 _ rfl,rfl,
    advanceKnown _ _ _ _ _ (by decide),fun _ h k d => advanceRegOther _ _ _ _ _ h k d⟩

theorem loadAt5 (e : Entry c p s) (stable : Stable p s t) (loaded : Loaded c p t)
    (pc : t.regs.get? .PC = some (sitePC c.base 5)) {a : Address} (field : c.writable a)
    (ptr : t.regs.get? .x11 = some a)
    (value : mappedBytes (p.view t) a 8 = c.original a) :
    ∃ u, ClosedStep c p t u (event c 5 (some (false,a,8))) ∧ Stable p s u ∧ Loaded c p u ∧
      u.regs.get? .PC = some (sitePC c.base 6) ∧ u.mem = t.mem ∧
      u.regs.get? .x14 = some (c.original a) ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x14 → u.regs.get? r = t.regs.get? r := by
  have known := read11 (prepare c.base 5 t) _ ((prepareRead (by decide)).trans ptr)
  have obs : observed c.base (siteAt 5) t = event c 5 (some (false,a,8)) := by
    change (⟨_, _, (t.regs.get? .x11).map (fun x => (false,x + 0#64,8))⟩ : Observation) = _
    rw [ptr]
    simp only [Option.map_some,BitVec.add_zero];rfl
  have h := e.closedLoad stable loaded 5 pc (.Regidx 11) (.Regidx 14) .x14 id 0
    a a rfl known (.inl field) (BitVec.add_zero _) (wordAligned e field) (fun _ => rfl) (by decide) rfl
  dsimp only at h
  rw [obs,value] at h
  exact ⟨_,h.1,h.2.1,h.2.2,advancePc c.base 5 6 t .x14 _ rfl,rfl,
    advanceKnown _ _ _ _ _ (by decide),fun _ h k d => advanceRegOther _ _ _ _ _ h k d⟩

theorem storeAt7 (e : Entry c p s) (stable : Stable p s t) (loaded : Loaded c p t)
    (pc : t.regs.get? .PC = some (sitePC c.base 7)) {a : Address} (field : c.writable a)
    (ptr : t.regs.get? .x11 = some a) (noneVal : t.regs.get? .x13 = some vacant) :
    ∃ u, ClosedStep c p t u (event c 7 (some (true,a,8))) ∧ Stable p s u ∧ Loaded c p u ∧
      u.regs.get? .PC = some (sitePC c.base 8) ∧
      u.mem = (patchWord t (p.physical a) vacant).mem ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → u.regs.get? r = t.regs.get? r := by
  have obs : observed c.base (siteAt 7) t = event c 7 (some (true,a,8)) := by
    change (⟨_, _, (t.regs.get? .x11).map (fun x => (true,x + 0#64,8))⟩ : Observation) = _
    rw [ptr]
    simp only [Option.map_some,BitVec.add_zero];rfl
  have h := e.closedStore stable loaded 7 pc (.Regidx 13) (.Regidx 11) 0 vacant a a rfl
    (read13 _ _ ((prepareRead (by decide)).trans noneVal))
    (read11 _ _ ((prepareRead (by decide)).trans ptr))
    (BitVec.add_zero _) field (wordAligned e field)
  rw [obs] at h
  refine ⟨_,h.1,h.2.1,h.2.2,?_,?_,fun _ f g => storeOther _ _ _ _ _ _ f g⟩
  · rw [← readyAddress c.base 7 8 rfl]
    exact read_put _ _ _
  · exact VarintLength.RISCV64.patchWord_mem_congr _ _ _ _ rfl

end Libp2p.PromiseDropPeer.RISCV64
