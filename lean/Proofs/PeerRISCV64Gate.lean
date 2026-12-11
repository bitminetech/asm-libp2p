import Proofs.PeerRISCV64Execution
import Proofs.PeerReference
import Proofs.ShellPollSetRISCV64RAM
import Proofs.VarintGetRISCV64Steps
import Proofs.ShellSizeRISCV64Steps

noncomputable section
namespace Libp2p.Peer.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open ConnHandle.RISCV64 (read_x2 read_x5 read_x10 write_x5)
open MplexHeader.RISCV64 (Outside mapped_equal)
open VarintLength.RISCV64 (applyPeerWrites_regs mappedBytes_peers region_contains_offset)

variable [placement : Placement]

theorem raw_bounds {c : Call} {p : Mapping} {s : Machine}
    (b : Boundary c p s) (live : c.raw ≠ 0) :
    c.raw.toNat % 8 = 0 ∧ c.raw.toNat + 8 ≤ c.extent := by
  rw [b.initialRaw] at live ⊢
  obtain ⟨_, align, fit, noWrap⟩ := candidate_bounds b.geometry
    (fun offset => mappedBytes (p.view s) (c.node + BitVec.ofNat 64 offset) 8)
    (c.initialWord p s) live
  simp only [rawResult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt noWrap]
  exact ⟨align, fit⟩

theorem gate_span {c : Call} {p : Mapping} {s : Machine}
    (b : Boundary c p s) (live : c.raw ≠ 0) : Span c.state c.gateAddress 4 := by
  have fit := (raw_bounds b live).2
  intro i hi
  change c.state.Contains (c.node + c.raw + 4#64 + BitVec.ofNat 64 i)
  rw [show c.raw = BitVec.ofNat 64 c.raw.toNat from (BitVec.ofNat_toNat 64 c.raw).symm, VarintLength.RISCV64.address_offset,
    VarintLength.RISCV64.address_offset]
  exact region_contains_offset _ b.stateValid _ (by change c.raw.toNat + (4 + i) < c.extent; omega)

private theorem gate_aligned {c : Call} {p : Mapping} {s : Machine}
    (b : Boundary c p s) (live : c.raw ≠ 0) : c.gateAddress.toNat % 4 = 0 := by
  have aligned : c.raw.toNat % 8 = 0 := (raw_bounds b live).1
  have addr : c.gateAddress = c.node + BitVec.ofNat 64 (c.raw.toNat + 4) := by
    simp [Call.gateAddress, BitVec.ofNat_add, BitVec.add_assoc]
  have raw4 : c.raw.toNat % 4 = 0 := by omega
  rw [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
  have big : 4 ∣ 2^64 := by decide
  rw [Nat.mod_mod_of_dvd _ big, Nat.add_mod, Nat.mod_mod_of_dvd _ big]
  have offsetAligned : (c.raw.toNat + 4) % 4 = 0 := by omega
  have nodeAligned : c.node.toNat % 4 = 0 := by have := b.stateAligned; omega
  rw [offsetAligned, nodeAligned]

theorem gate_unchanged {c : Call} {p : Mapping} {s t : Machine}
    (b : Boundary c p s) (live : c.raw ≠ 0)
    (frame : Outside p s t [c.frame,c.out]) :
    mappedBytes (p.view t) c.gateAddress 4 = mappedBytes (p.view s) c.gateAddress 4 := by
  apply mapped_equal
  intro i hi
  have inside := gate_span b live i hi
  change (t.mem[(p.physical (c.gateAddress + BitVec.ofNat 64 i)).toNat]?).getD 0 = _
  apply congrArg (fun word : Option (BitVec 8) => word.getD 0)
  apply frame
  intro region member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rintro ⟨v, belongs, hit⟩
  rcases member with rfl | rfl
  · exact b.frameState v belongs _ inside hit
  · exact b.outputState v belongs _ inside hit

set_option linter.unusedSimpArgs false in
omit placement in
private theorem gate_vmem_from_RAM {mapping : LinuxMapping} {s : Machine} {address base offset : Address}
    (status : BitVec 64) (mode : SATPMode)
    (atStatus : s.regs.get? .mstatus = some status) (mp : _get_Mstatus_MPRV status = 0#1)
    (user : s.regs.get? .cur_privilege = some .User)
    (translateMode : (translationMode .User).run s = .ok mode s)
    (ram : OrdinaryRead mapping s address 4 (.Load .Data)) (aligned : address.toNat % 4 = 0)
    (pointer : s.regs.get? .x5 = some base) (sum : base + offset = address)
    (unmasked : (transform_effective_address (.Virtaddr address) (.Load .Data)).run s = .ok (.Virtaddr address) s) :
    (vmem_read (.Regidx 5#5) offset 4 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes mapping address 4)) s := by
  have reads : (rX_bits (.Regidx 5#5)).run s = .ok base s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x5 base pointer]
  have source : (get_transformed_data_addr (.Regidx 5#5) offset (.Load .Data) 4).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr address)) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, reads,
      sum, unmasked]
  have mappedRead := ShellPollSet.RISCV64.four_vmem_from_RAM status mode atStatus mp user translateMode ram aligned
  simp only [EStateM.run] at source mappedRead
  simp [vmem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, source, mappedRead]

omit placement in
private theorem execute_load_gate (s : Machine) (word : BitVec 32)
    (read : (vmem_read (.Regidx 5) 4#64 4 (.Load .Data) false false false).run s = .ok (.Ok word) s) :
    (execute_LOAD 4 (.Regidx 5) (.Regidx 5) false 4).run s =
      .ok (.Retire_Success ()) (put s .x5 (word.signExtend 64)) := by
  have asserted : ((LeanRV64D.assert (4 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, asserted, RETIRE_SUCCESS]
  erw [read]
  rfl

theorem Active.readGate {c : Call} {p : Mapping} {s t : Machine}
    (b : Boundary c p s) (a : Active c p s t 18) (live : c.raw ≠ 0)
    (pointer : t.regs.get? .x5 = some (c.node + c.raw))
    (kept : Outside p s t [c.frame,c.out]) :
    let word := mappedBytes (p.view s) c.gateAddress 4
    let u := advanceRegister c.base 18 t .x5 (word.signExtend 64)
    ClosedStep c p 18 t u ∧ Active c p s u 19 := by
  let word := mappedBytes (p.view s) c.gateAddress 4
  refine ⟨⟨?_, ?_⟩, a.register .x5 _ rfl (by decide) rfl⟩
  · simp only [observed, wrapperEvent, pointer, Option.map_some]
  · intro writes safe
    obtain ⟨stable, _, ready⟩ := b.peerReady a.stable a.loaded 18 a.pc writes safe
    let m := prepare c.base 18 (VarintLength.RISCV64.applyPeerWrites t writes)
    have prep := stable.put .nextPC (sequential c.base 18) rfl
    obtain ⟨status, mode, atStatus, mp, user, modeRun⟩ := b.dataProfile _ prep
    have ram := (b.gateRead _ prep live).ordinary
    have carrier : m.regs.get? .x5 = some (c.node + c.raw) := by
      rw [show m = prepare c.base 18 (VarintLength.RISCV64.applyPeerWrites t writes) from rfl,
        prepare_read (by decide), applyPeerWrites_regs]
      exact pointer
    have keptBytes := (mappedBytes_peers p t c.gateAddress 4 writes (fun w hw j hj =>
      (safe w hw).2 c.state (by simp [Call.loans]) _ (gate_span b live j hj))).trans
      (gate_unchanged b live kept)
    have read := gate_vmem_from_RAM status mode atStatus mp user modeRun ram
      (gate_aligned b live) carrier rfl (b.gateUnmasked _ prep live)
    change (vmem_read (.Regidx 5) 4#64 4 (.Load .Data) false false false).run m =
      .ok (.Ok (mappedBytes (p.view (VarintLength.RISCV64.applyPeerWrites t writes)) c.gateAddress 4)) m at read
    rw [keptBytes] at read
    rw [← advance_peers]
    exact ready.write_register .x5 (word.signExtend 64) (by decide) (execute_load_gate m word read)

def branchState (base : Address) (i : Fin 28) (s : Machine) (taken : Bool) : Machine :=
  let u := prepare base i s
  let dst := if taken then sitePC base 22 else sequential base i
  put (if taken then put u .nextPC dst else u) .PC dst

theorem Active.branch {c : Call} {p : Mapping} {s t : Machine} {i j : Fin 28}
    (b : Boundary c p s) (a : Active c p s t i) (left right : regidx) (disp : BitVec 13)
    (x y : Address) (taken : Bool) (decision : taken = decide (x = y))
    (instr : (siteAt i).scalar = .BTYPE (disp, right, left, .BEQ))
    (lhs : ∀ m, m.regs = (prepare c.base i t).regs → (rX_bits left).run m = .ok x m)
    (rhs : ∀ m, m.regs = (prepare c.base i t).regs → (rX_bits right).run m = .ok y m)
    (dest : sitePC c.base i + disp.signExtend 64 = sitePC c.base 22)
    (next : (if taken then sitePC c.base 22 else sequential c.base i) = sitePC c.base j)
    (obs : observed c.base i t = wrapperEvent c i) :
    ClosedStep c p i t (branchState c.base i t taken) ∧ Active c p s (branchState c.base i t taken) j := by
  let target := if taken then sitePC c.base 22 else sequential c.base i
  have choose (u : Machine) :
      (if x = y then put u .nextPC (sitePC c.base 22) else u) =
      (if taken then put u .nextPC target else u) := by
    by_cases h : x = y <;> simp [target, decision, h]
  have state {u : Machine} (stable : Stable p s u) :
      Stable p s (if taken then put (prepare c.base i u) .nextPC target else prepare c.base i u) := by
    have pre := stable.put .nextPC (sequential c.base i) rfl
    cases taken <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      first | exact pre | exact pre.put .nextPC target rfl
  refine ⟨⟨obs, ?_⟩, ⟨(state a.stable).put .PC target rfl, a.loaded.memory ?_,
    (read_put _ _ _).trans (congrArg some next), ?_⟩⟩
  · intro writes safe
    obtain ⟨stable, _, ready⟩ := b.peerReady a.stable a.loaded i a.pc writes safe
    let u := prepare c.base i (VarintLength.RISCV64.applyPeerWrites t writes)
    have regs : u.regs = (prepare c.base i t).regs := by
      simp only [u, prepare_peers, applyPeerWrites_regs]
    have atSite : u.regs.get? .PC = some (sitePC c.base i) := by
      rw [regs, prepare_read (by decide)]
      exact a.pc
    have compressed := (b.profile _ (stable.put .nextPC (sequential c.base i) rfl)).1
    have ran := VarintGet.RISCV64.execute_beq u (sitePC c.base i) x y left right disp
      (sitePC c.base 22) atSite (lhs u regs) (rhs u regs) dest b.gateTarget compressed
    rw [choose] at ran
    have resume : (if taken then put u .nextPC target else u).regs.get? .nextPC = some target := by
      cases taken <;> exact read_put _ _ _
    have edge := ready.retire (by rw [instr]; exact ran) target resume
    have commute : branchState c.base i (VarintLength.RISCV64.applyPeerWrites t writes) taken =
        VarintLength.RISCV64.applyPeerWrites (branchState c.base i t taken) writes := by
      cases taken <;> simp [branchState, prepare_peers, VarintLength.RISCV64.put_peers]
    rw [← commute]
    exact edge
  · cases taken <;> rfl
  · unfold branchState
    rw [read_put_other _ _ _ _ (by decide)]
    cases taken
    · exact (prepare_read (by decide)).trans a.stack
    · exact (read_put_other _ _ _ _ (by decide)).trans ((prepare_read (by decide)).trans a.stack)

theorem branch_other (base : Address) (i : Fin 28) (s : Machine) (taken : Bool)
    (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) :
    (branchState base i s taken).regs.get? r = s.regs.get? r := by
  unfold branchState
  rw [read_put_other _ _ _ _ pc]
  cases taken
  · exact prepare_read next
  · exact (read_put_other _ _ _ _ next).trans (prepare_read next)

theorem branch_mem (base : Address) (i : Fin 28) (s : Machine) (taken : Bool) :
    (branchState base i s taken).mem = s.mem := by cases taken <;> rfl

end Libp2p.Peer.RISCV64
