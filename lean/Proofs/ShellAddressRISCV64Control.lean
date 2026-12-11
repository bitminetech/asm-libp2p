import Proofs.ShellAddressRISCV64Operands
import Proofs.ShellSizeRISCV64Steps

namespace Libp2p.ShellAddress.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (applyPeerWrites aligned_offset execute_relative_jump)
open ShellSockaddr.RISCV64 (readX5 readX6 readX7 readX28)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3200000

def selected (base : Address) (i : Fin 40) (t : Machine) (dest : Address) (take : Bool) : Machine :=
  if take then jumpAdvanced base i t dest
  else put (prepared base i t) .PC (sequentialTarget base i)

theorem selectPC (base : Address) (i : Fin 40) (t : Machine) (dest : Address) (take : Bool) :
    (selected base i t dest take).regs.get? .PC = some (if take then dest else sequentialTarget base i) := by
  cases take <;> exact read_put _ _ _

theorem selectReg (base : Address) (i : Fin 40) (t : Machine) (dest : Address) (take : Bool)
    (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) :
    (selected base i t dest take).regs.get? r = t.regs.get? r := by
  cases take <;> simp [selected, jumpAdvanced, prepared, read_put_other, pc, next]

theorem selectLive {p : Placement} {s t : Machine} {base input output length stop : Address}
    (b : Boundary p s base input output length stop) (h : Live p s t base input output length)
    (loaded : ImageMapped (p.view s) base) (i : Fin 40) (dest : Address) (take : Bool) :
    Live p s (selected base i t dest take) base input output length := by
  cases take
  · refine Live.keep b ((h.stable.put .nextPC _ rfl).put .PC _ rfl) h.frame ?_ loaded
    exact (selectReg base i t dest false .x10 (by decide) (by decide)).trans h.inputArg
  · refine Live.keep b (stable_jump h.stable base i dest) h.frame ?_ loaded
    exact (selectReg base i t dest true .x10 (by decide) (by decide)).trans h.inputArg

theorem selectMemory (base : Address) (i : Fin 40) (t : Machine) (dest : Address) (take : Bool) :
    (selected base i t dest take).mem = t.mem := by cases take <;> rfl

theorem execBranch (s : Machine) (a b : regidx) (opEq : Bool) (x y pc dest : Address) (d : BitVec 13)
    (atPC : s.regs.get? .PC = some pc) (rx : (rX_bits a).run s = .ok x s)
    (ry : (rX_bits b).run s = .ok y s) (target : pc + sign_extend (m := 64) d = dest)
    (even : Sail.BitVec.access dest 0 = 0#1) (ext : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE d b a (if opEq then .BEQ else .BNE)).run s =
      .ok (.Retire_Success ()) (if ((x == y) == opEq) then put s .nextPC dest else s) := by
  have branch := permit_jump s dest even ext
  cases opEq <;> by_cases hit : x = y <;>
    simp [execute_BTYPE, run_bind, run_pure, run_read s .PC pc atPC, rx, ry, RETIRE_SUCCESS,
      hit, target, branch, beq_iff_eq]

theorem closedBranch {p : Placement} {s t : Machine} {base input output length stop : Address}
    (b : Boundary p s base input output length stop) (h : Live p s t base input output length)
    (i j : Fin 40) (pc : t.regs.get? .PC = some (sitePC base i)) (d : BitVec 13) (a c : regidx)
    (eq : Bool) (x y : Address)
    (inst : (siteAt i).scalar = .BTYPE (d,c,a,if eq then .BEQ else .BNE))
    (dest : sitePC base i + sign_extend (m := 64) d = sitePC base j)
    (even : (siteAt j).offset % 2 = 0)
    (rx : ∀ u : Machine, u.regs = (prepared base i t).regs → (rX_bits a).run u = .ok x u)
    (ry : ∀ u : Machine, u.regs = (prepared base i t).regs → (rX_bits c).run u = .ok y u) :
    ClosedSingle p s base input output length stop i t
      (selected base i t (sitePC base j) ((x == y) == eq)) := by
  intro writes safe
  obtain ⟨stable', loaded⟩ := local_context h.stable h.image writes safe
  let u := applyPeerWrites t writes
  let v := prepared base i u
  let k := ((x == y) == eq)
  let target := sitePC base j
  let upd := if k then put v .nextPC target else v
  have upc : u.regs.get? .PC = some (sitePC base i) := by simpa only [u, applyPeerWrites_regs] using pc
  have vpc : v.regs.get? .PC = some (sitePC base i) := by
    simpa only [v, prepared, read_put_other _ _ _ _ (by decide : .PC ≠ .nextPC)] using upc
  have regs : v.regs = (prepared base i t).regs := prepared_regs_peers base i t writes
  have ext := (b.profile v (stable'.put .nextPC _ rfl)).1
  have instruction : (executeScalar (siteAt i).scalar).run v = .ok (.Retire_Success ()) upd := by
    rw [inst]
    exact execBranch v a c eq x y _ target d vpc (rx v regs) (ry v regs) dest
      (aligned_offset base b.even (siteAt j).offset even) ext
  have next : upd.regs.get? .nextPC = some (if k then target else sequentialTarget base i) := by
    unfold upd
    cases k <;> exact read_put _ _ _
  have run := actual_step b stable' loaded i upc _ instruction next
  have after : put upd .PC (if k then target else sequentialTarget base i) =
      applyPeerWrites (selected base i t target k) writes := by
    unfold upd v u
    cases k <;> simp [selected, jumpAdvanced, prepared, put_peers]
  simpa only [u, observe_peers, after] using run

theorem closedJump {p : Placement} {s t : Machine} {base input output length stop : Address}
    (b : Boundary p s base input output length stop) (h : Live p s t base input output length)
    (i j : Fin 40) (pc : t.regs.get? .PC = some (sitePC base i)) (d : BitVec 21)
    (inst : (siteAt i).scalar = .JAL (d,.Regidx 0))
    (dest : sitePC base i + sign_extend (m := 64) d = sitePC base j)
    (even : (siteAt j).offset % 2 = 0) :
    ClosedSingle p s base input output length stop i t (selected base i t (sitePC base j) true) := by
  intro writes safe
  obtain ⟨stable', loaded⟩ := local_context h.stable h.image writes safe
  let u := applyPeerWrites t writes
  let v := prepared base i u
  have upc : u.regs.get? .PC = some (sitePC base i) := by simpa only [u, applyPeerWrites_regs] using pc
  have vpc : v.regs.get? .PC = some (sitePC base i) := by
    simpa only [v, prepared, read_put_other _ _ _ _ (by decide : .PC ≠ .nextPC)] using upc
  have ext := b.profile v (stable'.put .nextPC _ rfl)
  have instRun : (executeScalar (siteAt i).scalar).run v = .ok (.Retire_Success ()) (put v .nextPC (sitePC base j)) := by
    rw [inst]
    exact execute_relative_jump v _ (sequentialTarget base i) _ d vpc (read_put _ _ _) dest
      (aligned_offset base b.even (siteAt j).offset even) ⟨ext.1, ext.2⟩
  have run := actual_step b stable' loaded i upc _ instRun (read_put _ _ _)
  simpa [u, v, observe_peers, selected, jumpAdvanced, prepared, put_peers] using run

theorem preparedRead {t u : Machine} {base : Address} {i : Fin 40}
    (regs : u.regs = (prepared base i t).regs) (r : Register) (v : RegisterType r)
    (distinct : r ≠ .nextPC) (known : t.regs.get? r = some v) : u.regs.get? r = some v := by
  rw [regs, prepared, read_put_other _ _ _ _ distinct]
  exact known

theorem readX29 (s : Machine) (v : Address) (known : s.regs.get? .x29 = some v) :
    (rX_bits (.Regidx 29)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x29 v known]

theorem readX30 (s : Machine) (v : Address) (known : s.regs.get? .x30 = some v) :
    (rX_bits (.Regidx 30)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x30 v known]

theorem unsigned {n : Nat} (w : BitVec n) : extend_value true w = w.setWidth 64 := rfl

private theorem length_from_RAM {mapping : LinuxMapping} {s : Machine} {address base offset : Address}
    (status : BitVec 64) (mode : SATPMode)
    (atStatus : s.regs.get? .mstatus = some status) (mp : _get_Mstatus_MPRV status = 0#1)
    (user : s.regs.get? .cur_privilege = some .User)
    (translateMode : (translationMode .User).run s = .ok mode s)
    (ram : OrdinaryRead mapping s address 4 (.Load .Data)) (aligned : address.toNat % 4 = 0)
    (pointer : s.regs.get? .x11 = some base) (sum : base + offset = address)
    (unmasked : (transform_effective_address (.Virtaddr address) (.Load .Data)).run s = .ok (.Virtaddr address) s) :
    (vmem_read (.Regidx 11#5) offset 4 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes mapping address 4)) s := by
  have reads : (rX_bits (.Regidx 11#5)).run s = .ok base s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 base pointer]
  have source : (get_transformed_data_addr (.Regidx 11#5) offset (.Load .Data) 4).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr address)) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, reads,
      sum, unmasked]
  have mappedRead := ShellPollSet.RISCV64.four_vmem_from_RAM status mode atStatus mp user translateMode ram aligned
  simp only [EStateM.run] at source mappedRead
  simp [vmem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, source, mappedRead]

theorem extentLoad {p : Placement} {s : Machine} {base input output length stop : Address}
    (b : Boundary p s base input output length stop) (loaded : ImageMapped (p.view s) base)
    (pc : s.regs.get? .PC = some (sitePC base 0)) :
    ClosedSingle p s base input output length stop 0 s
      (writeAdvanced base 0 s .x5 ((value p s input length).extent.setWidth 64)) := by
  intro writes safe
  obtain ⟨stable', imageHere⟩ := local_context (Stable.refl p s) loaded writes safe
  let u := applyPeerWrites s writes
  let v := prepared base 0 u
  have atPC : u.regs.get? .PC = some (sitePC base 0) := by simpa only [u, applyPeerWrites_regs] using pc
  have before : Stable p s v := stable'.put .nextPC _ rfl
  obtain ⟨status, mode, atStatus, mp, user, translation⟩ := b.dataProfile v before
  have ram := (b.readLength v before).ordinary
  have aligned : length.toNat % 4 = 0 := by have := b.lengthAligned; omega
  have readPtr : v.regs.get? .x11 = some length := by
    simpa only [v, u, prepared, put_peers, applyPeerWrites_regs, read_put_other _ _ _ _ (by decide : .x11 ≠ .nextPC)] using b.argLength
  have readWord := length_from_RAM status mode atStatus mp user translation ram
    aligned readPtr (BitVec.add_zero length) (b.lengthUnmasked v before)
  have raw : mappedBytes (p.view v) length 4 = (value p s input length).extent := by
    change mappedBytes (p.view (applyPeerWrites s writes)) length 4 = mappedBytes (p.view s) length 4
    apply VarintLength.RISCV64.mappedBytes_peers
    intro w member j inside hit
    exact (safe w member).2 (.inr (.inl (.inr ⟨j, inside, hit⟩)))
  rw [raw] at readWord
  have body : (executeScalar (siteAt 0).scalar).run v =
      .ok (.Retire_Success ()) (put v .x5 ((value p s input length).extent.setWidth 64)) := by
    change (execute_LOAD 0 (.Regidx 11) (.Regidx 5) true 4).run v = _
    exact executeUnsignedLoad v _ 0 _ _ 4 (.inr (.inl rfl)) _ readWord (by rfl)
  have result := actual_step b stable' imageHere 0 atPC (sequentialTarget base 0) body
    (by simp only [v, prepared, read_put_other _ _ _ _ (by decide : .nextPC ≠ .x5), read_put])
  simpa only [u, v, observe_peers, writeAdvanced, prepared, finishAt, put_peers] using result

end Libp2p.ShellAddress.RISCV64
