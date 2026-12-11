import Proofs.ShellAddressRISCV64Locality
import Proofs.ShellSockaddrRISCV64Operands
import Proofs.ShellPollEventsRISCV64RAM

namespace Libp2p.ShellAddress.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open ShellSockaddr.RISCV64 (patchWidth WriteAt executeStore virtualWrite storeVM patch_regs patch_mem
  patchWidth_commute_peers mapped_congr span_offset readX5 readX6 readX7 readX10 readX11 readX12 readX28)
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers address_offset)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2500000

structure Live (p : Placement) (s t : Machine) (base input output length : Address) : Prop where
  stable : Stable p s t
  frame : MemoryFrame p output s t
  inputArg : t.regs.get? .x10 = some input
  outputArg : t.regs.get? .x12 = some output
  lengthArg : t.regs.get? .x11 = some length
  image : ImageMapped (p.view t) base

theorem Live.initial {p : Placement} {s : Machine} {base input output length stop : Address}
    (b : Boundary p s base input output length stop) (imageHere : ImageMapped (p.view s) base) :
    Live p s s base input output length :=
  ⟨Stable.refl p s, fun _ _ => rfl, b.argInput, b.argOutput, b.argLength, imageHere⟩

theorem Live.keep {p : Placement} {s u : Machine} {base input output length stop : Address}
    (b : Boundary p s base input output length stop)
    (stable : Stable p s u) (memory : MemoryFrame p output s u)
    (inputArg : u.regs.get? .x10 = some input) (entryImage : ImageMapped (p.view s) base) :
    Live p s u base input output length :=
  ⟨stable, memory, inputArg, (stable.1.registers .x12 rfl).trans b.argOutput,
    (stable.1.registers .x11 rfl).trans b.argLength, image_frame b memory entryImage⟩

theorem Live.readInput {p : Placement} {s t : Machine} {base input output length stop : Address}
    (b : Boundary p s base input output length stop) (h : Live p s t base input output length)
    (off n : Nat) (fits : off + n ≤ nativeExtent p s length) :
    mappedBytes (p.view t) (input + BitVec.ofNat 64 off) n =
      mappedBytes (p.view s) (input + BitVec.ofNat 64 off) n := by
  apply mapped_congr
  intro i inside
  rw [address_offset]
  let a := p.physical (input + BitVec.ofNat 64 (off + i))
  have borrowed : Input p s input length a := Or.inl ⟨off + i, by omega, rfl⟩
  have eq := h.frame a (fun own => b.separate a own (.inr (.inl borrowed)))
  simpa only [Placement.view] using congrArg (fun v : Option (BitVec 8) => v.getD 0) eq

/-- A prefix can continue into any proved return tail. -/
def Prefix (p : Placement) (initial : Machine) (base input output length stop : Address) (sites : List Nat) (s t : Machine) : Prop :=
  ∀ tail final, ClosedExecution base stop (PeerSafe p initial base input output length stop) t tail final →
    ClosedExecution base stop (PeerSafe p initial base input output length stop) s
      (sites.map (publicEvent base input output length) ++ tail) final

theorem Prefix.nil {p : Placement} {base input output length stop : Address} {initial s : Machine} :
    Prefix p initial base input output length stop [] s s := by intro _ _ run; exact run

theorem Prefix.cons {p : Placement} {base input output length stop : Address} {initial s t u : Machine}
    {i : Fin 40} {indices : List Nat}
    (h : ClosedSingle p initial base input output length stop i s t)
    (obs : observe base (siteAt i) s = publicEvent base input output length i.val)
    (tail : Prefix p initial base input output length stop indices t u) :
    Prefix p initial base input output length stop (i.val :: indices) s u := by
  intro events final run
  have next := h.cons (tail events final run)
  rw [obs] at next
  exact next

theorem Prefix.append {p : Placement} {base input output length stop : Address} {initial s t u : Machine}
    {a b : List Nat} (first : Prefix p initial base input output length stop a s t)
    (second : Prefix p initial base input output length stop b t u) :
    Prefix p initial base input output length stop (a ++ b) s u := by
  intro events final run
  simpa only [List.map_append, List.append_assoc] using first _ _ (second events final run)

theorem aligned_at (p : Address) (off n : Nat) (width : n = 2 ∨ n = 4 ∨ n = 8)
    (baseAligned : p.toNat % 8 = 0) (displacement : off % n = 0)
    (valid : p.toNat + off < 2^64) : (p + BitVec.ofNat 64 off).toNat % n = 0 := by
  have exactSum : (p + BitVec.ofNat 64 off).toNat = p.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off < 2^64 by omega), Nat.mod_eq_of_lt valid]
  rw [exactSum, Nat.add_mod, displacement, Nat.add_zero]
  rcases width with rfl | rfl | rfl <;> omega

open Sail.ConcurrencyInterfaceV1.PreSail

theorem executeUnsignedLoad (s t : Machine) (offset : BitVec 12) (src dst : regidx)
    (n : Nat) (width : n = 2 ∨ n = 4 ∨ n = 8) (word : BitVec (8 * n))
    (rd : (vmem_read src (sign_extend (m := 64) offset) n (.Load .Data) false false false).run s = .ok (.Ok word) s)
    (wr : (wX_bits dst (extend_value (n != 8) word)).run s = .ok () t) :
    (execute_LOAD offset src dst (n != 8) n).run s = .ok (.Retire_Success ()) t := by
  have grant : ((PreSail.assert (n ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := by
    rcases width with rfl | rfl | rfl <;> rfl
  simp only [execute_LOAD, run_bind, run_pure, RETIRE_SUCCESS, grant]
  rw [rd]
  simp only [run_bind, wr, run_pure]

theorem half_from_RAM {mapping : LinuxMapping} {s : Machine} {address base offset : Address}
    (status : BitVec 64) (mode : SATPMode)
    (atStatus : s.regs.get? .mstatus = some status) (mp : _get_Mstatus_MPRV status = 0#1)
    (user : s.regs.get? .cur_privilege = some .User)
    (translateMode : (translationMode .User).run s = .ok mode s)
    (ram : OrdinaryRead mapping s address 2 (.Load .Data)) (aligned : address.toNat % 2 = 0)
    (pointer : s.regs.get? .x10 = some base) (sum : base + offset = address)
    (unmasked : (transform_effective_address (.Virtaddr address) (.Load .Data)).run s = .ok (.Virtaddr address) s) :
    (vmem_read (.Regidx 10#5) offset 2 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes mapping address 2)) s := by
  have reads : (rX_bits (.Regidx 10#5)).run s = .ok base s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x10 base pointer]
  have source : (get_transformed_data_addr (.Regidx 10#5) offset (.Load .Data) 2).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr address)) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, reads,
      sum, unmasked]
  have mappedRead := ShellPollEvents.RISCV64.half_vmem_from_RAM status mode atStatus mp user translateMode ram aligned
  simp only [EStateM.run] at source mappedRead
  simp [vmem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, source, mappedRead]

theorem closedLoad {p : Placement} {s t : Machine} {base input output length stop : Address}
    (b : Boundary p s base input output length stop) (h : Live p s t base input output length)
    (i : Fin 40) (atPC : t.regs.get? .PC = some (sitePC base i))
    (off n : Nat) (width : n = 2 ∨ n = 4 ∨ n = 8) (fit : off + n ≤ nativeExtent p s length) (offsetAligned : off % n = 0)
    (offsetEq : sign_extend (m := 64) (BitVec.ofNat 12 off) = BitVec.ofNat 64 off)
    (dst : regidx) (r : Register) (neq : .nextPC ≠ r) (registerType : RegisterType r = Address)
    (encoded : (siteAt i).scalar = .LOAD (BitVec.ofNat 12 off, .Regidx 10, dst, n != 8, n))
    (writesValue : ∀ (u : Machine) (v : Address),
      (wX_bits dst v).run u = .ok () (put u r (registerType.symm ▸ v))) :
    ClosedSingle p s base input output length stop i t
      (writeAdvanced base i t r (registerType.symm ▸
        extend_value (n != 8) (mappedBytes (p.view s) (input + BitVec.ofNat 64 off) n))) := by
  intro writes safe
  obtain ⟨stable', loaded⟩ := local_context h.stable h.image writes safe
  let u := applyPeerWrites t writes
  let address := input + BitVec.ofNat 64 off
  have pc : u.regs.get? .PC = some (sitePC base i) := by simpa only [u, applyPeerWrites_regs] using atPC
  have before : Stable p s (prepared base i u) := stable'.put .nextPC _ rfl
  obtain ⟨status, mode, atStatus, mp, user, translation⟩ := b.dataProfile _ before
  have ram := (b.read _ before off n width fit offsetAligned).ordinary
  have unmasked := b.readUnmasked _ before address (span_offset input (nativeExtent p s length) off 1 b.inputValid (by omega))
  have readPtr : (prepared base i u).regs.get? .x10 = some input := by
    simpa only [u, prepared, put_peers, applyPeerWrites_regs, read_put_other _ _ _ _ (by decide : .x10 ≠ .nextPC)] using h.inputArg
  have aligned : address.toNat % n = 0 := aligned_at input off n width
    b.inputAligned offsetAligned (by have bound := b.inputValid; change input.toNat + nativeExtent p s length ≤ 2^64 at bound; omega)
  have readWord : (vmem_read (.Regidx 10) (BitVec.ofNat 64 off) n (.Load .Data) false false false).run (prepared base i u) =
      .ok (.Ok (mappedBytes (p.view (prepared base i u)) address n)) (prepared base i u) := by
    rcases width with rfl | rfl | rfl
    · exact half_from_RAM status mode atStatus mp user translation ram aligned readPtr rfl unmasked
    · exact Libp2p.ShellPollSet.RISCV64.socket_vmem_from_RAM status mode atStatus mp user translation ram aligned readPtr rfl unmasked
    · exact Libp2p.ShellSize.RISCV64.input_vmem_from_RAM status mode atStatus mp user translation ram aligned readPtr rfl unmasked
  have bytes : mappedBytes (p.view (prepared base i u)) address n = mappedBytes (p.view s) address n := by
    change mappedBytes (p.view (applyPeerWrites t writes)) address n = _
    rw [mappedBytes_peers p t address n writes, h.readInput b off n fit]
    intro w member j inside hit
    apply (safe w member).2
    right
    left
    exact Or.inl ⟨off + j, by omega, by simpa only [address, address_offset] using hit⟩
  rw [bytes, ← offsetEq] at readWord
  have handler := executeUnsignedLoad _ _ _ _ _ n width _ readWord (writesValue _ _)
  have instruction : (executeScalar (siteAt i).scalar).run (prepared base i u) =
      .ok (.Retire_Success ()) (put (prepared base i u) r
        (registerType.symm ▸ extend_value (n != 8) (mappedBytes (p.view s) address n))) := by
    rw [encoded]
    exact handler
  have result := actual_step b stable' loaded i pc (sequentialTarget base i) instruction
    (by simp only [prepared, read_put_other _ _ _ _ neq, read_put])
  simpa only [u, address, observe_peers, writeAdvanced, prepared, finishAt, put_peers] using result

def stored (base : Address) (i : Fin 40) (n : Nat) (physical : Address) (value : BitVec (8 * n)) (t : Machine) : Machine :=
  put (patchWidth n (prepared base i t) physical value) .PC (sequentialTarget base i)

theorem closedStore {p : Placement} {s t : Machine} {base input output length stop : Address}
    (b : Boundary p s base input output length stop) (h : Live p s t base input output length)
    (i : Fin 40) (atPC : t.regs.get? .PC = some (sitePC base i))
    (n : Nat) (width : n = 2 ∨ n = 4 ∨ n = 8) (off : BitVec 12)
    (src dst : regidx) (word ptr address : Address)
    (effective : ptr + sign_extend (m := 64) off = address) (aligned : address.toNat % n = 0)
    (source : ∀ u : Machine, u.regs = (prepared base i t).regs → (rX_bits src).run u = .ok word u)
    (destination : ∀ u : Machine, u.regs = (prepared base i t).regs → (rX_bits dst).run u = .ok ptr u)
    (grant : ∀ u, Stable p s u → WriteAt u address (p.physical address) n)
    (owned : ∀ j < n, Output p output (p.physical address + BitVec.ofNat 64 j))
    (inst : (siteAt i).scalar = .STORE (off, src, dst, n)) :
    ClosedSingle p s base input output length stop i t (stored base i n (p.physical address) (word.setWidth (8 * n)) t) := by
  intro writes safe
  obtain ⟨stable', loaded⟩ := local_context h.stable h.image writes safe
  let u := applyPeerWrites t writes
  let v := prepared base i u
  have pc : u.regs.get? .PC = some (sitePC base i) := by simpa only [u, applyPeerWrites_regs] using atPC
  have before : Stable p s v := stable'.put .nextPC _ rfl
  obtain ⟨status, mode, atStatus, mp, user, translation⟩ := b.dataProfile _ before
  have ram := grant v before
  let value := word.setWidth (8 * n)
  have wr := virtualWrite ram width aligned value status mode atStatus mp user translation
  have regs : v.regs = (prepared base i t).regs := prepared_regs_peers base i t writes
  have store := storeVM ram dst ptr (sign_extend (m := 64) off) (destination v regs) effective value wr
  have handler : (executeScalar (siteAt i).scalar).run v =
      .ok (.Retire_Success ()) (patchWidth n v (p.physical address) value) := by
    rw [inst]
    exact executeStore _ _ off src dst n width word (source v regs) store
  have result := actual_step b stable' loaded i pc (sequentialTarget base i) handler
    (by rw [patch_regs]; exact read_put _ _ _)
  have disjoint : ∀ w ∈ writes, ∀ j < n, w.1 ≠ p.physical address + BitVec.ofNat 64 j := by
    intro w member j inside hit
    exact (safe w member).2 (.inr (.inr (.inl (hit ▸ owned j inside))))
  simpa only [v, u, observe_peers, prepared, put_peers, patchWidth_commute_peers _ _ _ _ _ disjoint, stored] using result

theorem nativeOwned {p : Placement} {s : Machine} {base input output length stop : Address}
    (b : Boundary p s base input output length stop) (off n : Nat) (fits : off + n ≤ 32) :
    ∀ j < n, Output p output (p.physical (output + BitVec.ofNat 64 off) + BitVec.ofNat 64 j) := by
  intro j within
  rw [b.contiguousOutput off j (by omega)]
  exact ⟨off + j, by omega, rfl⟩

theorem storeLive {p : Placement} {s t : Machine} {base input output length stop : Address}
    (b : Boundary p s base input output length stop) (h : Live p s t base input output length)
    (entryImage : ImageMapped (p.view s) base)
    (i : Fin 40) (n : Nat) (a : Address) (v : BitVec (8 * n))
    (owned : ∀ j < n, Output p output (a + BitVec.ofNat 64 j)) :
    Live p s (stored base i n a v t) base input output length := by
  have st := stable_patch (h.stable.put .nextPC (sequentialTarget base i) rfl) n a v (fun j hj => b.ordinaryOutput _ (owned j hj))
  have framed : MemoryFrame p output s (stored base i n a v t) := by
    intro q away
    change (patchWidth n (prepared base i t) a v).mem[q.toNat]? = _
    rw [patch_mem (prepared base i t) t n a v rfl]
    exact frame_patch h.frame n a v owned q away
  apply Live.keep b (st.put .PC (sequentialTarget base i) rfl) framed _ entryImage
  simp only [stored, prepared, read_put_other _ _ _ _ (by decide : .x10 ≠ .PC), patch_regs,
    read_put_other _ _ _ _ (by decide : .x10 ≠ .nextPC), h.inputArg]


theorem writeLive {p : Placement} {s t : Machine} {base input output length stop : Address}
    (b : Boundary p s base input output length stop) (h : Live p s t base input output length)
    (entryImage : ImageMapped (p.view s) base)
    (i : Fin 40) (r : Register) (v : RegisterType r)
    (allowed : volatile r = true) (notInput : .x10 ≠ r) :
    Live p s (writeAdvanced base i t r v) base input output length := by
  apply Live.keep b (stable_write h.stable base i r v allowed) h.frame _ entryImage
  simp only [writeAdvanced, finishAt, prepared, read_put_other _ _ _ _ (by decide : .x10 ≠ .PC),
    read_put_other _ _ _ _ notInput, read_put_other _ _ _ _ (by decide : .x10 ≠ .nextPC), h.inputArg]

theorem next_written (base : Address) (i j : Fin 40) (t : Machine) (r : Register) (v : RegisterType r)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    (writeAdvanced base i t r v).regs.get? .PC = some (sitePC base j) := by
  rw [← next_pc base i j adjacent]
  exact read_put _ _ _

theorem next_store (base : Address) (i j : Fin 40) (t : Machine) (n : Nat) (a : Address) (v : BitVec (8 * n))
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    (stored base i n a v t).regs.get? .PC = some (sitePC base j) := by
  rw [← next_pc base i j adjacent]
  exact read_put _ _ _

theorem single_cons {p : Placement} {s t u initial : Machine} {base input output length stop : Address}
    (h : Live p initial s base input output length)
    {i : Fin 40} {indices : List Nat}
    (one : ClosedSingle p initial base input output length stop i s t)
    (tail : Prefix p initial base input output length stop indices t u) :
    Prefix p initial base input output length stop (i.val :: indices) s u :=
  Prefix.cons one (observe_public i h.inputArg h.outputArg h.lengthArg) tail

theorem closedImmediate {p : Placement} {s t : Machine} {base input output length stop : Address}
    (b : Boundary p s base input output length stop) (h : Live p s t base input output length)
    (i : Fin 40) (pc : t.regs.get? .PC = some (sitePC base i)) (r : Register) (dst : regidx)
    (imm : BitVec 12) (value : RegisterType r) (notNext : .nextPC ≠ r)
    (inst : (siteAt i).scalar = .ITYPE (imm, .Regidx 0, dst, .ADDI))
    (setter : ∀ u : Machine, (wX_bits dst ((0 : Address) + sign_extend (m := 64) imm)).run u =
      .ok () (put u r value)) :
    ClosedSingle p s base input output length stop i t (writeAdvanced base i t r value) := by
  apply closed_write b h.stable h.image i pc r value notNext
  intro u _
  rw [inst]
  exact Libp2p.ShellSize.RISCV64.execute_addi _ _ _ _ _ _ rfl (setter u)

theorem nativeStore {p : Placement} {s t : Machine} {base input output length stop : Address}
    (b : Boundary p s base input output length stop) (h : Live p s t base input output length)
    (i : Fin 40) (pc : t.regs.get? .PC = some (sitePC base i)) (off n : Nat)
    (width : n = 2 ∨ n = 4 ∨ n = 8) (fits : off + n ≤ 32) (offAlign : off % n = 0)
    (offsetEq : sign_extend (m := 64) (BitVec.ofNat 12 off) = BitVec.ofNat 64 off)
    (src : regidx) (word : Address)
    (source : ∀ u : Machine, u.regs = (prepared base i t).regs → (rX_bits src).run u = .ok word u)
    (encoded : (siteAt i).scalar = .STORE (BitVec.ofNat 12 off, src, .Regidx 12, n)) :
    ClosedSingle p s base input output length stop i t
      (stored base i n (p.physical (output + BitVec.ofNat 64 off)) (word.setWidth (8 * n)) t) := by
  have aligned := aligned_at output off n width b.outputAligned offAlign
    (by have bound := b.outputValid; change output.toNat + 32 ≤ 2^64 at bound; omega)
  apply closedStore b h i pc n width _ src (.Regidx 12) word output (output + BitVec.ofNat 64 off)
    (congrArg (output + ·) offsetEq) aligned source _ _ (nativeOwned b off n fits) encoded
  · intro u regs
    apply readX12
    rw [regs, prepared, read_put_other _ _ _ _ (by decide : .x12 ≠ .nextPC)]
    exact h.outputArg
  · exact fun u stable => b.write u stable off n width fits offAlign

end Libp2p.ShellAddress.RISCV64
