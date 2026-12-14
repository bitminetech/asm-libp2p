import Proofs.QAckedRISCV64Lookup

namespace Libp2p.QAcked.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline
open Discv5.RISCV64.LinuxRAM hiding Placement
open Handle.RISCV64 (Machine)
open QStreamOf.RISCV64 (Observation)
open VarintLength.RISCV64 (patchWord applyPeerWrites applyPeerWrites_regs put_patch_commute
  mappedBytes_peers patchWord_commute_peers address_offset patchWord_mem_congr)
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000

variable [placement : Placement] {c : Call} {p : Mapping} {s t u : Machine}
  {saved : Fin 13 → Address} {i j : Fin 48}


structure Resumed (c : Call) (p : Mapping) (s u : Machine) (saved : Fin 13 → Address) (i : Fin 48) : Prop where
  live : Live c p s u i
  mem : u.mem = (withOffset c p s saved).mem
  stack : GPR.x2.get u c.frame
  ack : GPR.x9.get u c.ack
  state : GPR.x18.get u c.state

theorem invoke (e : Entry c p s saved) :
    ∃ u, Prefix c p s (setupPath.map (eventAt c) ++
      (QStreamOf.RISCV64.path c.leaf).map (QStreamOf.RISCV64.expectedEvent c.leaf)) u ∧
      Resumed c p s u saved 22 := by
  obtain ⟨m,saveRun,h⟩ := save e
  obtain ⟨t,args,r⟩ := arguments e h
  have pc : t.regs.get? .PC = some (QStreamOf.RISCV64.sitePC c.leaf.base 0) := by
    change _ = some (c.leaf.base + 0#64)
    rw [BitVec.add_zero];exact r.pc
  obtain ⟨u,run,st,_,mem⟩ := QStreamOf.RISCV64.closed_refinement
    (lookupBoundary e r) (lookupImage e r) pc r.link
  obtain ⟨inside,back⟩ := childPrefix e run
  have grant : Writable c (c.slot 15) := .inl ⟨15,rfl⟩
  have img : ImageMapped (p.view u) c.base := by
    have image := keepImage e r.img grant (BitVec.ofNat 64 c.lookup.result)
    unfold QStreamOf.RISCV64.resultState at mem
    simp only [Discv5.RISCV64.LinuxRAM.Placement.view,mem]
    exact image
  have after : u.mem = (withOffset c p s saved).mem :=
    mem.trans (patchWord_mem_congr _ _ _ _ r.mem)
  refine ⟨u,(saveRun.append args).append inside,⟨stableLookup r.st st,img,back⟩,after,?_,?_,?_⟩
  · exact (st.1.registers .x2 rfl).trans r.stack
  · exact (st.1.registers .x9 rfl).trans r.ack
  · exact (st.1.registers .x18 rfl).trans r.state

def lookupWord (c : Call) := BitVec.ofNat 64 c.lookup.result

theorem wordZero (e : Entry c p s saved) : lookupWord c = 0#64 ↔ c.lookup.result = 0 := by
  by_cases miss : c.lookup.result = 0
  · simp [lookupWord,miss]
  · have hit := c.lookup.result_eq_offset.mp miss
    have equal : c.lookup.result = c.lookup.slot := by
      rw [QStreamOf.Lookup.result,if_pos hit.1,if_pos hit.2.1,if_pos hit.2.2.1,if_pos hit.2.2.2]
    have bound := e.valid (stateRegion c) (by simp [regions])
    change c.state.toNat + c.lookup.extent ≤ 2^64 at bound
    have fit := (flight_fits _ miss).1
    constructor
    · intro zero
      have hx := congrArg BitVec.toNat zero
      rw [lookupWord,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at hx
      exact hx
    · exact fun bad => False.elim (miss bad)

theorem loadOffset (e : Entry c p s saved) (h : Resumed c p s t saved 22) :
    ∃ u, ClosedStep c p 22 t u ∧ Resumed c p s u saved 23 ∧ GPR.x10.get u (lookupWord c) := by
  have cell : word p t (c.slot 15) = lookupWord c :=
    (sameData h.mem p _ 8).trans (read_slot e 15 _ _)
  refine ⟨_,closed_load e h.live .x2 .x10 120 rfl h.stack (a:=c.slot 15) rfl
    (.inl (slot_span e 15)) (slot_aligned e 15) cell rfl,
    ⟨live_advance h.live _ _ rfl,h.mem,advance_keeps (by decide) h.stack,
    advance_keeps (by decide) h.ack,advance_keeps (by decide) h.state⟩,advance_get _ _ _ _ _⟩

end Libp2p.QAcked.RISCV64
