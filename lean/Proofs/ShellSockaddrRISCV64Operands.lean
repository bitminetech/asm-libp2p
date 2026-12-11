import Proofs.ShellSockaddrRISCV64Locality
import Proofs.ShellSizeRISCV64RAM

namespace Libp2p.ShellSockaddr.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.ShellRoom.RISCV64 (Stable)
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers address_offset)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2500000

structure Live (p : Placement) (s t : Machine) (base input output length : Address) : Prop where
  stable : Stable p s t
  frame : MemoryFrame p output length s t
  inputArg : t.regs.get? .x10 = some input
  outputArg : t.regs.get? .x11 = some output
  lengthArg : t.regs.get? .x12 = some length
  image : ImageMapped (p.view t) base

theorem Live.initial {p : Placement} {s : Machine} {base input output length stop : Address}
    (b : Boundary p s base input output length stop) (imageHere : ImageMapped (p.view s) base) :
    Live p s s base input output length :=
  ⟨Libp2p.ShellRoom.RISCV64.Stable.refl p s, fun _ _ => rfl, b.argInput, b.argOutput, b.argLength, imageHere⟩

theorem Live.keep {p : Placement} {s u : Machine} {base input output length stop : Address}
    (b : Boundary p s base input output length stop)
    (stable : Stable p s u) (memory : MemoryFrame p output length s u)
    (inputArg : u.regs.get? .x10 = some input) (entryImage : ImageMapped (p.view s) base) :
    Live p s u base input output length :=
  ⟨stable, memory, inputArg, (stable.1.registers .x11 rfl).trans b.argOutput,
    (stable.1.registers .x12 rfl).trans b.argLength, image_frame b memory entryImage⟩

theorem Live.readInput {p : Placement} {s t : Machine} {base input output length stop : Address}
    (b : Boundary p s base input output length stop) (h : Live p s t base input output length)
    (off n : Nat) (fits : off + n ≤ 32) :
    mappedBytes (p.view t) (input + BitVec.ofNat 64 off) n =
      mappedBytes (p.view s) (input + BitVec.ofNat 64 off) n := by
  apply mapped_congr
  intro i inside
  rw [address_offset]
  let a := p.physical (input + BitVec.ofNat 64 (off + i))
  have borrowed : Input p input a := ⟨off + i, by omega, rfl⟩
  have eq := h.frame a (fun own => b.separate a own (.inr (.inl borrowed)))
  simpa only [Placement.view] using congrArg (fun v : Option (BitVec 8) => v.getD 0) eq

/-- A prefix can continue into any proved return tail. -/
def Prefix (p : Placement) (base input output length stop : Address) (sites : List Nat) (s t : Machine) : Prop :=
  ∀ tail final, ClosedExecution base stop (PeerSafe p base input output length stop) t tail final →
    ClosedExecution base stop (PeerSafe p base input output length stop) s
      (sites.map (publicEvent base input output length) ++ tail) final

theorem Prefix.nil {p : Placement} {base input output length stop : Address} {s : Machine} :
    Prefix p base input output length stop [] s s := by intro _ _ run; exact run

theorem Prefix.cons {p : Placement} {base input output length stop : Address} {s t u : Machine}
    {i : Fin 33} {indices : List Nat}
    (h : ClosedSingle p base input output length stop i s t)
    (obs : observe base (siteAt i) s = publicEvent base input output length i.val)
    (tail : Prefix p base input output length stop indices t u) :
    Prefix p base input output length stop (i.val :: indices) s u := by
  intro events final run
  have next := h.cons (tail events final run)
  rw [obs] at next
  exact next

theorem Prefix.append {p : Placement} {base input output length stop : Address} {s t u : Machine}
    {a b : List Nat} (first : Prefix p base input output length stop a s t)
    (second : Prefix p base input output length stop b t u) :
    Prefix p base input output length stop (a ++ b) s u := by
  intro events final run
  simpa only [List.map_append, List.append_assoc] using first _ _ (second events final run)

theorem aligned_at (p : Address) (off n : Nat) (width : n = 2 ∨ n = 4 ∨ n = 8)
    (baseAligned : p.toNat % 8 = 0) (displacement : off % n = 0)
    (valid : p.toNat + off < 2^64) : (p + BitVec.ofNat 64 off).toNat % n = 0 := by
  have exactSum : (p + BitVec.ofNat 64 off).toNat = p.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off < 2^64 by omega), Nat.mod_eq_of_lt valid]
  rw [exactSum, Nat.add_mod, displacement, Nat.add_zero]
  rcases width with rfl | rfl | rfl <;> omega

theorem closedLoad {p : Placement} {s t : Machine} {base input output length stop : Address}
    (b : Boundary p s base input output length stop) (h : Live p s t base input output length)
    (i : Fin 33) (atPC : t.regs.get? .PC = some (sitePC base i))
    (off n : Nat) (width : n = 4 ∨ n = 8) (fit : off + n ≤ 32) (offsetAligned : off % n = 0)
    (offsetEq : sign_extend (m := 64) (BitVec.ofNat 12 off) = BitVec.ofNat 64 off)
    (dst : regidx) (r : Register) (neq : .nextPC ≠ r) (registerType : RegisterType r = Address)
    (encoded : (siteAt i).scalar = .LOAD (BitVec.ofNat 12 off, .Regidx 10, dst, n == 4, n))
    (writesValue : ∀ (u : Machine) (v : Address),
      (wX_bits dst v).run u = .ok () (put u r (registerType.symm ▸ v))) :
    ClosedSingle p base input output length stop i t
      (writeAdvanced base i t r (registerType.symm ▸
        extend_value (n == 4) (mappedBytes (p.view s) (input + BitVec.ofNat 64 off) n))) := by
  intro writes safe
  obtain ⟨stable', loaded⟩ := local_context h.stable h.image writes safe
  let u := applyPeerWrites t writes
  let address := input + BitVec.ofNat 64 off
  have pc : u.regs.get? .PC = some (sitePC base i) := by simpa only [u, applyPeerWrites_regs] using atPC
  have before : Stable p s (prepared base i u) := stable'.put .nextPC _ rfl
  obtain ⟨status, mode, atStatus, mp, user, translation⟩ := b.dataProfile _ before
  have ram := (b.read _ before off n width fit offsetAligned).ordinary
  have unmasked := b.readUnmasked _ before address (span_offset input 32 off 1 b.inputValid (by omega))
  have readPtr : (prepared base i u).regs.get? .x10 = some input := by
    simpa only [u, prepared, put_peers, applyPeerWrites_regs, read_put_other _ _ _ _ (by decide : .x10 ≠ .nextPC)] using h.inputArg
  have aligned : address.toNat % n = 0 := aligned_at input off n (width.elim (fun eq => .inr (.inl eq)) (fun eq => .inr (.inr eq)))
    b.inputAligned offsetAligned (by have bound := b.inputValid; change input.toNat + 32 ≤ 2^64 at bound; omega)
  have readWord : (vmem_read (.Regidx 10) (BitVec.ofNat 64 off) n (.Load .Data) false false false).run (prepared base i u) =
      .ok (.Ok (mappedBytes (p.view (prepared base i u)) address n)) (prepared base i u) := by
    rcases width with rfl | rfl
    · exact Libp2p.ShellPollSet.RISCV64.socket_vmem_from_RAM status mode atStatus mp user translation ram aligned readPtr rfl unmasked
    · exact Libp2p.ShellSize.RISCV64.input_vmem_from_RAM status mode atStatus mp user translation ram aligned readPtr rfl unmasked
  have bytes : mappedBytes (p.view (prepared base i u)) address n = mappedBytes (p.view s) address n := by
    change mappedBytes (p.view (applyPeerWrites t writes)) address n = _
    rw [mappedBytes_peers p t address n writes, h.readInput b off n fit]
    intro w member j inside hit
    apply (safe w member).2
    right
    left
    exact ⟨off + j, by omega, by simpa only [address, address_offset] using hit⟩
  rw [bytes, ← offsetEq] at readWord
  have handler := executeLoad _ _ _ _ _ n width _ readWord (writesValue _ _)
  have instruction : (executeScalar (siteAt i).scalar).run (prepared base i u) =
      .ok (.Retire_Success ()) (put (prepared base i u) r
        (registerType.symm ▸ extend_value (n == 4) (mappedBytes (p.view s) address n))) := by
    rw [encoded]
    exact handler
  have result := actual_step b stable' loaded i pc (sequentialTarget base i) instruction
    (by simp only [prepared, read_put_other _ _ _ _ neq, read_put])
  simpa only [u, address, observe_peers, writeAdvanced, prepared, finishAt, put_peers] using result

def stored (base : Address) (i : Fin 33) (n : Nat) (physical : Address) (value : BitVec (8 * n)) (t : Machine) : Machine :=
  put (patchWidth n (prepared base i t) physical value) .PC (sequentialTarget base i)

theorem closedStore {p : Placement} {s t : Machine} {base input output length stop : Address}
    (b : Boundary p s base input output length stop) (h : Live p s t base input output length)
    (i : Fin 33) (atPC : t.regs.get? .PC = some (sitePC base i))
    (n : Nat) (width : n = 2 ∨ n = 4 ∨ n = 8) (off : BitVec 12)
    (src dst : regidx) (word ptr address : Address)
    (effective : ptr + sign_extend (m := 64) off = address) (aligned : address.toNat % n = 0)
    (source : ∀ u : Machine, u.regs = (prepared base i t).regs → (rX_bits src).run u = .ok word u)
    (destination : ∀ u : Machine, u.regs = (prepared base i t).regs → (rX_bits dst).run u = .ok ptr u)
    (grant : ∀ u, Stable p s u → WriteAt u address (p.physical address) n)
    (owned : ∀ j < n, Output p output length (p.physical address + BitVec.ofNat 64 j))
    (inst : (siteAt i).scalar = .STORE (off, src, dst, n)) :
    ClosedSingle p base input output length stop i t (stored base i n (p.physical address) (word.setWidth (8 * n)) t) := by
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
    ∀ j < n, Output p output length (p.physical (output + BitVec.ofNat 64 off) + BitVec.ofNat 64 j) := by
  intro j within
  rw [b.contiguousOutput off j (by omega)]
  exact .inl ⟨off + j, by omega, rfl⟩

theorem lengthOwned {p : Placement} {s : Machine} {base input output length stop : Address}
    (b : Boundary p s base input output length stop) :
    ∀ j < 8, Output p output length (p.physical length + BitVec.ofNat 64 j) := by
  intro j within
  rw [b.contiguousLength j within]
  exact .inr ⟨j, within, rfl⟩

theorem storeLive {p : Placement} {s t : Machine} {base input output length stop : Address}
    (b : Boundary p s base input output length stop) (h : Live p s t base input output length)
    (entryImage : ImageMapped (p.view s) base)
    (i : Fin 33) (n : Nat) (a : Address) (v : BitVec (8 * n))
    (owned : ∀ j < n, Output p output length (a + BitVec.ofNat 64 j)) :
    Live p s (stored base i n a v t) base input output length := by
  have st := stable_patch (h.stable.put .nextPC (sequentialTarget base i) rfl) n a v (fun j hj => b.ordinaryOutput _ (owned j hj))
  have framed : MemoryFrame p output length s (stored base i n a v t) := by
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
    (i : Fin 33) (r : Register) (v : RegisterType r)
    (allowed : Libp2p.ShellRoom.RISCV64.volatile r = true) (notInput : .x10 ≠ r) :
    Live p s (writeAdvanced base i t r v) base input output length := by
  apply Live.keep b (stable_write h.stable base i r v allowed) h.frame _ entryImage
  simp only [writeAdvanced, finishAt, prepared, read_put_other _ _ _ _ (by decide : .x10 ≠ .PC),
    read_put_other _ _ _ _ notInput, read_put_other _ _ _ _ (by decide : .x10 ≠ .nextPC), h.inputArg]

theorem next_written (base : Address) (i j : Fin 33) (t : Machine) (r : Register) (v : RegisterType r)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    (writeAdvanced base i t r v).regs.get? .PC = some (sitePC base j) := by
  rw [← next_pc base i j adjacent]
  exact read_put _ _ _

theorem next_store (base : Address) (i j : Fin 33) (t : Machine) (n : Nat) (a : Address) (v : BitVec (8 * n))
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    (stored base i n a v t).regs.get? .PC = some (sitePC base j) := by
  rw [← next_pc base i j adjacent]
  exact read_put _ _ _

theorem single_cons {p : Placement} {s t u initial : Machine} {base input output length stop : Address}
    (h : Live p initial s base input output length)
    {i : Fin 33} {indices : List Nat}
    (one : ClosedSingle p base input output length stop i s t)
    (tail : Prefix p base input output length stop indices t u) :
    Prefix p base input output length stop (i.val :: indices) s u :=
  Prefix.cons one (observe_public i h.inputArg h.outputArg h.lengthArg) tail

theorem closedImmediate {p : Placement} {s t : Machine} {base input output length stop : Address}
    (b : Boundary p s base input output length stop) (h : Live p s t base input output length)
    (i : Fin 33) (pc : t.regs.get? .PC = some (sitePC base i)) (r : Register) (dst : regidx)
    (imm : BitVec 12) (value : RegisterType r) (notNext : .nextPC ≠ r)
    (inst : (siteAt i).scalar = .ITYPE (imm, .Regidx 0, dst, .ADDI))
    (setter : ∀ u : Machine, (wX_bits dst ((0 : Address) + sign_extend (m := 64) imm)).run u =
      .ok () (put u r value)) :
    ClosedSingle p base input output length stop i t (writeAdvanced base i t r value) := by
  apply closed_write b h.stable h.image i pc r value notNext
  intro u _
  rw [inst]
  exact Libp2p.ShellSize.RISCV64.execute_addi _ _ _ _ _ _ rfl (setter u)

theorem readX5 (s : Machine) (v : Address) (known : s.regs.get? .x5 = some v) :
    (rX_bits (.Regidx 5)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x5 v known]

theorem readX6 (s : Machine) (v : Address) (known : s.regs.get? .x6 = some v) :
    (rX_bits (.Regidx 6)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x6 v known]

theorem readX7 (s : Machine) (v : Address) (known : s.regs.get? .x7 = some v) :
    (rX_bits (.Regidx 7)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x7 v known]

theorem readX10 (s : Machine) (v : Address) (known : s.regs.get? .x10 = some v) :
    (rX_bits (.Regidx 10)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x10 v known]

theorem readX11 (s : Machine) (v : Address) (known : s.regs.get? .x11 = some v) :
    (rX_bits (.Regidx 11)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 v known]

theorem readX12 (s : Machine) (v : Address) (known : s.regs.get? .x12 = some v) :
    (rX_bits (.Regidx 12)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 v known]

theorem readX28 (s : Machine) (v : Address) (known : s.regs.get? .x28 = some v) :
    (rX_bits (.Regidx 28)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x28 v known]


theorem nativeStore {p : Placement} {s t : Machine} {base input output length stop : Address}
    (b : Boundary p s base input output length stop) (h : Live p s t base input output length)
    (i : Fin 33) (pc : t.regs.get? .PC = some (sitePC base i)) (off n : Nat)
    (width : n = 2 ∨ n = 4 ∨ n = 8) (fits : off + n ≤ 32) (offAlign : off % n = 0)
    (offsetEq : sign_extend (m := 64) (BitVec.ofNat 12 off) = BitVec.ofNat 64 off)
    (src : regidx) (word : Address)
    (source : ∀ u : Machine, u.regs = (prepared base i t).regs → (rX_bits src).run u = .ok word u)
    (encoded : (siteAt i).scalar = .STORE (BitVec.ofNat 12 off, src, .Regidx 11, n)) :
    ClosedSingle p base input output length stop i t
      (stored base i n (p.physical (output + BitVec.ofNat 64 off)) (word.setWidth (8 * n)) t) := by
  have aligned := aligned_at output off n width b.outputAligned offAlign
    (by have bound := b.outputValid; change output.toNat + 32 ≤ 2^64 at bound; omega)
  apply closedStore b h i pc n width _ src (.Regidx 11) word output (output + BitVec.ofNat 64 off)
    (congrArg (output + ·) offsetEq) aligned source _ _ (nativeOwned b off n fits) encoded
  · intro u regs
    apply readX11
    rw [regs, prepared, read_put_other _ _ _ _ (by decide : .x11 ≠ .nextPC)]
    exact h.outputArg
  · exact fun u stable => b.write u stable off n width fits offAlign

theorem outputLength {p : Placement} {s t : Machine} {base input output length stop : Address}
    (b : Boundary p s base input output length stop) (h : Live p s t base input output length)
    (i : Fin 33) (pc : t.regs.get? .PC = some (sitePC base i)) (value : Address)
    (known : t.regs.get? .x7 = some value)
    (encoded : (siteAt i).scalar = .STORE (0, .Regidx 7, .Regidx 12, 8)) :
    ClosedSingle p base input output length stop i t (stored base i 8 (p.physical length) value t) := by
  have effective : length + sign_extend (m := 64) (0 : BitVec 12) = length := BitVec.add_zero _
  have same : value.setWidth (8 * 8) = value := BitVec.setWidth_eq _
  rw [← same]
  apply closedStore b h i pc 8 (.inr (.inr rfl)) 0 (.Regidx 7) (.Regidx 12) value length length
    effective b.lengthAligned _ _ b.writeLength (lengthOwned b) encoded
  · intro u regs
    apply readX7
    rw [regs, prepared, read_put_other _ _ _ _ (by decide : .x7 ≠ .nextPC)]
    exact known
  · intro u regs
    apply readX12
    rw [regs, prepared, read_put_other _ _ _ _ (by decide : .x12 ≠ .nextPC)]
    exact h.lengthArg

end Libp2p.ShellSockaddr.RISCV64
